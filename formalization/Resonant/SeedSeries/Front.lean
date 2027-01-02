module
public import Resonant.SeedSeries.Pointwise

@[expose] public noncomputable section
namespace Corner.SeedSeries
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {N n m k l i j : ℕ} {v : Normal} {R U : Family N} {a b c s r t h I : ℝ}
  {x y : E N} {f g u w χ : Line} {p q z : Field N} {O K : Set (E N)}
  {Y Z F G : E N → Line} {W : Coeff N}
open Shell ShellInvariant
variable {S T P : Field N → Prop} {J : Retraction v}
open NormalODE
variable {ρ : Field N}
variable {D : Built v (0 : Field N) R} {B : Built v (seed N k I χ) U}
  {H : Built v p U}

def head (N m : ℕ) (f : Line) : E N → Line := tensor (term m quadrupole) f

structure Front (O : Set (E N)) (m : ℕ) (Y : E N → Line) (f : Line) : Prop where
  good : Admissible f
  higher : Vanish O (m+1) (Y-head N m f)

lemma front_atom (ho : Patch O) (hf : Admissible f) (m : ℕ) :
    Vanish O m (head N m f) := tier_atom ho ho.free (Quad.basic ho).smooth hf m

lemma Front.total (hy : Front O m Y f) (ho : Patch O) : Vanish O m Y := by
  have hh := Tier.drop hy.higher ho ho.free (Nat.le_succ m)
  simpa only [sub_add_cancel] using! hh.add (front_atom ho hy.good m)

lemma Front.congr (hy : Front O m Y f) (he : EqOn Z Y O) : Front O m Z f :=
  ⟨hy.good,hy.higher.congr (fun x hx => congrArg (· - head N m f x) (he hx))⟩

lemma Front.add (hy : Front O m Y f) (hz : Front O m Z g) :
    Front O m (Y+Z) (f+g) := by
  have he : head N m (f+g) = head N m f + head N m g :=
    funext fun _ => smul_add _ _ _
  exact ⟨hy.good.add hz.good,by rw [he,add_sub_add_comm]; exact hy.higher.add hz.higher⟩

lemma Front.sub_high (hy : Front O m Y f) (hz : Vanish O (m+1) Z) :
    Front O m (Y-Z) f := by
  refine ⟨hy.good,?_⟩
  rw [sub_right_comm]
  exact hy.higher.sub hz

lemma Front.solve (hy : Front O m Y f) (J : Retraction v) :
    Front O m (SeedSeries.solve J Y) (J.inv f) := by
  refine ⟨J.valid f,?_⟩
  have he := hy.higher.solve J
  rw [solve_sub,head,solve_tensor] at he
  exact he

lemma Front.image (hy : Front O m Y f) (ho : Patch O) (hv : Admissible v.lower) :
    Front O m (applyA v Y) (A v.lower f) := by
  refine ⟨hy.good.op hv,(hy.higher.applyA hv).congr fun x hx => ?_⟩
  have h₁ := (hy.total ho).at_point hx
  have h₂ := (front_atom ho hy.good m).at_point hx
  rw [show head N m (A v.lower f) = applyA v (head N m f) from (apply_tensor v _ _).symm]
  exact funext fun s => (A_sub _ (h₁.reg.of_le (by simp)) (h₂.reg.of_le (by simp)) s).symm

end Corner.SeedSeries
