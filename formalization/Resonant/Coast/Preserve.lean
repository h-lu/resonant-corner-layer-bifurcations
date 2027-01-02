module
public import Resonant.Coast.Frame

@[expose] public noncomputable section
namespace Corner.Coast
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Flatten
variable {N : ℕ} {d e : Data N} {x y z a n : E N} {u w f g p q : Field N}
  {i j k : ℕ} {ρ r s t C K ε : ℝ}
open RefBuild Mobile
variable {Φ Ψ : E N → E N} {B : ℕ → Data N} {P Q : ℕ → E N → E N} {X Y : ℕ → E N}

structure Preserves (d : Data N) (F : E N → E N) : Prop where
  smooth : ∀ x ∈ d.closed, ContDiffAt ℝ ∞ F x
  acts : ∀ f, ClassicalField d f → Neumann d (act F f)

lemma tangent_zero (hz : q x = 0) (hn : gradient q x ≠ 0) (v : E N) :
    fderiv ℝ q x (tang q v x) = 0 := by
  rw [tang,map_sub,map_smul,smul_eq_mul,denom_zero hz,mul_assoc,
    inv_mul_cancel₀ (grad_dir_pos hn).ne',mul_one,sub_self]

lemma adjusted_eq (hz : q x = 0) (v : E N) : adjust q (tang q v) x = tang q v x := by
  simp [adjust,hz]

lemma tangent_eq (hz : q x = 0) (ht : fderiv ℝ q x a = 0) :
    adjust q (tang q a) x = a := by simp [adjust,tang,hz,ht]

lemma preserve_tang (hd : Geometry d) (H : Defining d q) (v : E N) :
    Preserves d (adjust q (tang q v)) := by
  have hs (x) (hx : x ∈ d.closed) := tang_smooth (H.smooth _ hx) (H.pos hd hx) v
  have hg (x) (hx : x ∈ d.closed) := adjust_diff (H.smooth _ hx) (hs x hx) (H.pos hd hx)
  refine ⟨hg,?_⟩
  intro f hf x hx n hn
  have hx' := frontier_subset_closure hx
  have ht := H.edge x hx
  refine preserve_at hd hf hx ((H.smooth _ hx').of_le (by simp)) ht.nz ht.sign
    ((hg x hx').differentiableAt (by simp)) ?_ ?_ hn
  · rw [adjusted_eq ht.zero]
    exact tangent_zero ht.zero ht.nz v
  rw [adjusted_eq ht.zero]
  exact adjusted (H.smooth _ hx') ht.zero ht.nz (hs x hx')

lemma preserve_inside (H : Defining d q) (v : E N) :
    Preserves d (inside q v) := by
  have hs (x) (hx : x ∈ d.closed) : ContDiffAt ℝ ∞ (inside q v) x :=
    ((H.smooth _ hx).mul (H.smooth _ hx)).smul contDiffAt_const
  refine ⟨hs,?_⟩
  intro f hf x hx n hn
  have hx' := frontier_subset_closure hx
  have ht := H.edge x hx
  rw [d_act (hf.1 _ hx') ((hs x hx').differentiableAt (by simp))]
  have h₀ : inside q v x = 0 := by simp [inside,ht.zero]
  have he := ((ht.diff.hasFDerivAt.mul ht.diff.hasFDerivAt).smul_const v).fderiv
  have hh : fderiv ℝ (inside q v) x = 0 := by
    unfold inside
    erw [he]
    simp [ht.zero]
  simp [hh,h₀,Hess]

end Corner.Coast
