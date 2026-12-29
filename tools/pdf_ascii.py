"""Wrap pdfTeX Flate streams in the lossless PDF ASCIIHex filter.

Run once after the second TeX pass. This accepts only the classic single
cross-reference table emitted by the accompanying manuscript.
"""
from pathlib import Path
import re
import zlib

path = Path("MANUSCRIPT.pdf")
data = path.read_bytes()
start = int(data.rsplit(b"startxref\n", 1)[1].splitlines()[0])
table, trailer = data[start:].split(b"trailer\n")
head, size, *rows = table.splitlines()
if head != b"xref" or size != b"0 %d" % len(rows):
    raise ValueError("Expected a single cross-reference table")
objects = sorted((int(r[:10]), i) for i, r in enumerate(rows) if r.endswith(b" n "))
out = bytearray(data[:objects[0][0]])
count = 0
for (pos, i), (end, _) in zip(objects, objects[1:]+[(start, 0)]):
    item = data[pos:end]
    if not item.startswith(b"%d 0 obj\n" % i):
        raise ValueError("Unexpected object header")
    rows[i] = b"%010d 00000 n " % len(out)
    header, marker, body = item.partition(b"\nstream\n")
    if marker:
        length = re.search(rb"/Length (\d+) *\n", header)
        if length is None or header.count(b"/Filter /FlateDecode") != 1:
            raise ValueError("Unexpected stream dictionary")
        n = int(length[1])
        raw = body[:n]
        if not body[n:].lstrip().startswith(b"endstream"):
            raise ValueError("Length mismatch")
        zlib.decompress(raw)
        encoded = raw.hex().upper().encode("ascii") + b">"
        header = header[:length.start()] + b"/Length %d\n" % len(encoded) + header[length.end():]
        header = header.replace(b"/Filter /FlateDecode", b"/Filter [/ASCIIHexDecode /FlateDecode]")
        item = header + marker + encoded + body[n:]
        count += 1
    out.extend(item)
if not count:
    raise ValueError("No streams found")
trailer = trailer.split(b"startxref\n")[0] + b"startxref\n%d\n%%%%EOF\n" % len(out)
out.extend(b"\n".join([head, size, *rows, b"trailer", trailer]))
path.write_bytes(out)
print("ASCIIHex streams", count)
