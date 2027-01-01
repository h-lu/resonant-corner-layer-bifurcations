module
public import Resonant.Coast.Compact
public import Resonant.Smooth.Lift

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

def denom (q : Field N) (x : E N) := fderiv ℝ q x (gradient q x) + q x * q x

def tang (q : Field N) (v : E N) (x : E N) :=
  v - (fderiv ℝ q x v * (denom q x)⁻¹) • gradient q x

def adjust (q : Field N) (F : E N → E N) (x : E N) :=
  F x + q x • ((denom q x)⁻¹ •
    (fderiv ℝ (gradient q) x (F x) - fderiv ℝ F x (gradient q x)))

def inside (q : Field N) (v : E N) (x : E N) := (q x * q x) • v

lemma denom_zero (hz : q x = 0) : denom q x = fderiv ℝ q x (gradient q x) := by
  simp [denom,hz]

lemma Defining.pos (H : Defining d q) (hd : Geometry d) (hx : x ∈ d.closed) : 0 < denom q x := by
  by_cases hi : x ∈ d.Ω
  · rw [denom,← inner_gradient_left,real_inner_self_eq_norm_sq]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_self_pos.mpr (H.negative _ hi).ne)
  have h := H.edge x (hd.isOpen.frontier_eq.symm ▸ ⟨hx,hi⟩)
  rw [denom_zero h.zero]
  exact grad_dir_pos h.nz

lemma denom_smooth (hq : ContDiffAt ℝ ∞ q x) : ContDiffAt ℝ ∞ (denom q) x :=
  ((hq.fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply
    (hq.gradient_right (by simp : (∞:ℕ∞ω)+1 ≤ ∞))).add (hq.mul hq)

lemma tang_smooth (hq : ContDiffAt ℝ ∞ q x) (hp : 0 < denom q x) (v : E N) :
    ContDiffAt ℝ ∞ (tang q v) x :=
  contDiffAt_const.sub ((((hq.fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply
    contDiffAt_const).mul ((denom_smooth hq).inv hp.ne')).smul
      (hq.gradient_right (by simp : (∞:ℕ∞ω)+1 ≤ ∞)))

lemma adjust_diff (hq : ContDiffAt ℝ ∞ q x) (hF : ContDiffAt ℝ ∞ Φ x)
    (hp : 0 < denom q x) : ContDiffAt ℝ ∞ (adjust q Φ) x := by
  have hg := hq.gradient_right (by simp : (∞:ℕ∞ω)+1 ≤ ∞)
  exact hF.add (hq.smul (((denom_smooth hq).inv hp.ne').smul
    (((hg.fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply hF).sub
      ((hF.fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply hg))))

lemma adjusted (hq : ContDiffAt ℝ ∞ q x) (hz : q x = 0)
    (hn : gradient q x ≠ 0) (hF : ContDiffAt ℝ ∞ Φ x) :
    fderiv ℝ (adjust q Φ) x (gradient q x) = fderiv ℝ (gradient q) x (Φ x) := by
  let G := fun y => (denom q y)⁻¹ •
    (fderiv ℝ (gradient q) y (Φ y) - fderiv ℝ Φ y (gradient q y))
  have hg := hq.gradient_right (by simp : (∞:ℕ∞ω)+1 ≤ ∞)
  have hp : 0 < denom q x := by rw [denom_zero hz]; exact grad_dir_pos hn
  have h₁ : ContDiffAt ℝ ∞ G x := ((denom_smooth hq).inv hp.ne').smul
    (((hg.fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply hF).sub
      ((hF.fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply hg))
  have hh := (hq.differentiableAt (by simp)).hasFDerivAt.smul
    (h₁.differentiableAt (by simp)).hasFDerivAt
  have h : adjust q Φ = Φ + q • G := rfl
  rw [h,((hF.differentiableAt (by simp)).hasFDerivAt.add hh).fderiv,add_apply]
  simp [G,hz,denom_zero hz,smul_inv_smul₀ (grad_dir_pos hn).ne']

end Corner.Coast
