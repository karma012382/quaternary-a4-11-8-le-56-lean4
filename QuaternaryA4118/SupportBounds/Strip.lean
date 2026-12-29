import QuaternaryA4118.SupportBounds.Dark
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
namespace SupportBounds
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand EdgeProfiles SliceBounds
noncomputable section
variable {C A : Code} {i j k b : Nat} {o x : W} {m p n d t w q r z : Int}

variable {T X Y : List V} {D U : List PV} {P v : V} {y a : W} {B : Code}

variable {f : Mask}
theorem strip (hc : Valid C) (s : Realized C T t) (d : DarkMask T f) :
    ∃ A, Dark f A C (lsum T dark - 1) t := by
  induction s with
  | nil =>
    rw [lsum_cons,dark,nzO (zero _),lsum_nil]
    exact ⟨[],(fun _ h => nomatch h),zle_refl _,zle_refl _,zle_refl _⟩
  | @skip C B T _ sub vb _ ih =>
    obtain ⟨A,r⟩ := ih vb d
    exact ⟨A,fun _ h => sub _ (r.1 _ h),r.2⟩
  | @pair C B T _ x y f e hx hy sub eq vb _ ih =>
    obtain ⟨A,r⟩ := ih vb (fun _ h => d _ (.tail _ (.tail _ h)))
    rcases darkEdge f e d (.head _) with t|⟨t,i,j⟩
    · rw [darkLen,t,zzero_add]; exact ⟨A,fun _ h => sub _ (r.1 _ h),r.2⟩
    have u := apart hc hx sub r.1 (fun p a => by rw [eq]; zlin a y)
    have v := apart hc hy sub r.1 (fun p a => by rw [eq]; zlin a x)
    rw [darkLen,t,show 2+lsum T dark-1 = 2+(lsum T dark-1) by ring]
    exact ⟨_,darkTwo r sub u v hx hy (maxTwo f e) i j (zle_refl _)⟩
  | @tri C B T n x y a f h p e i j hx hy ha sub eq vb _ ih =>
    obtain ⟨A,r⟩ := ih vb (fun _ h => d _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ h)))))))
    have u := apart hc hx sub r.1 (fun b q => by rw [eq]; zlin zadd_le_add (q y) (q a))
    have v := apart hc hy sub r.1 (fun b q => by rw [eq]; zlin zadd_le_add (q x) (q a))
    have w := apart hc ha sub r.1 (fun b q => by rw [eq]; zlin zadd_le_add (q x) (q y))
    have nn : n ≤ 1+n := by zlin zzero_le_one
    have k := fun {m : Int} => darkThree (m:=m) r sub u v w hx hy ha (maxTwo f e) (maxTwo h i) (maxTwo p j)
    rw [darkLen,darkLen,darkLen]
    rcases darkEdge f e d (.head _) with t|⟨t,xx,xy⟩ <;>
      rcases darkEdge h i d (.tail _ (.tail _ (.head _))) with b|⟨b,yy,yz⟩ <;>
      rcases darkEdge p j d (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) with c|⟨c,zz,zx⟩ <;>
      rw [t,b,c]
    · rw [zzero_add,zzero_add,zzero_add]
      exact ⟨A,fun _ u => sub _ (r.1 _ u),r.2.1,by zlin zadd_le_add r.2.2.1 (by decide : (0:Int) ≤ 3),r.2.2.2⟩
    · have sol := darkTwo r sub w u ha hx (maxTwo p j) zz zx nn
      rw [show 0+(0+(2+lsum T dark))-1 = 2+(lsum T dark-1) by ring]; exact ⟨_,sol⟩
    · have sol := darkTwo r sub v w hy ha (maxTwo h i) yy yz nn
      rw [show 0+(2+(0+lsum T dark))-1 = 2+(lsum T dark-1) by ring]; exact ⟨_,sol⟩
    · have sol := k (m:=4) zx yy yz (by decide)
      rw [show 0+(2+(2+lsum T dark))-1 = 4+(lsum T dark-1) by ring]; exact ⟨_,sol⟩
    · have sol := darkTwo r sub u v hx hy (maxTwo f e) xx xy nn
      rw [show 2+(0+(0+lsum T dark))-1 = 2+(lsum T dark-1) by ring]; exact ⟨_,sol⟩
    · have sol := k (m:=4) xx xy zz (by decide)
      rw [show 2+(0+(2+lsum T dark))-1 = 4+(lsum T dark-1) by ring]; exact ⟨_,sol⟩
    · have sol := k (m:=4) xx xy yz (by decide)
      rw [show 2+(2+(0+lsum T dark))-1 = 4+(lsum T dark-1) by ring]; exact ⟨_,sol⟩
    · have sol := k (m:=6) xx xy yz (by decide)
      rw [show 2+(2+(2+lsum T dark))-1 = 6+(lsum T dark-1) by ring]; exact ⟨_,sol⟩

end
end SupportBounds
#print axioms SupportBounds.strip
