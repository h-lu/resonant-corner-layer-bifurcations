module
public import Resonant.Smooth.Level

@[expose] public noncomputable section
namespace Corner.Up
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e v a : E N} {r s : ℝ} {f g u V : Field N} {F Φ : E N → E N}


/-- Any tangential field can be corrected in the normal direction
without changing its boundary values. -/
def project (q : Field N) (v : E N) (y : E N) :=
  v - (fderiv ℝ q y v / fderiv ℝ q y (gradient q y)) • gradient q y

def correction (q : Field N) (F : E N → E N) (y : E N) :=
  F y + q y • ((fderiv ℝ q y (gradient q y))⁻¹ •
    (fderiv ℝ (gradient q) y (F y) - fderiv ℝ F y (gradient q y)))

lemma correction_at (hq : ContDiffAt ℝ 3 f x) (hz : f x = 0) (hn : gradient f x ≠ 0)
    (hF : ContDiffAt ℝ 2 F x) :
    fderiv ℝ (correction f F) x (gradient f x) = fderiv ℝ (gradient f) x (F x) := by
  let G := fun y => (fderiv ℝ f y (gradient f y))⁻¹ •
    (fderiv ℝ (gradient f) y (F y) - fderiv ℝ F y (gradient f y))
  have h₁ := hq.gradient_right (by decide : (2:ℕ∞ω)+1 ≤ 3)
  have h₂ : DifferentiableAt ℝ F x := hF.differentiableAt (by decide)
  have h₃ : ContDiffAt ℝ 1 G x := by
    have h₄ := h₁.of_le (by decide : (1:ℕ∞ω) ≤ 2)
    have h₅ := hq.fderiv_right (by decide : (1:ℕ∞ω)+1 ≤ 3)
    exact ((h₅.clm_apply h₄).inv (grad_dir_pos hn).ne').smul
      (((h₁.fderiv_right (by decide)).clm_apply (hF.of_le (by decide))).sub
        ((hF.fderiv_right (by decide)).clm_apply h₄))
  have hh := (hq.differentiableAt (by decide)).hasFDerivAt.smul
    (h₃.differentiableAt (by decide)).hasFDerivAt
  have h : correction f F = F + f • G := rfl
  rw [h,(h₂.hasFDerivAt.add hh).fderiv,add_apply]
  simp [G,hz,smul_inv_smul₀ (grad_dir_pos hn).ne']

lemma project_c (hq : ContDiffAt ℝ (n+1:ℕ) f x) (hn : gradient f x ≠ 0) (v) :
    ContDiffAt ℝ (n:ℕ∞ω) (project f v) x := by
  have h := hq.gradient_right (by simp : (n:ℕ∞ω)+1 ≤ ((n+1:ℕ):ℕ∞ω))
  have hd := hq.fderiv_right (by simp : (n:ℕ∞ω)+1 ≤ ((n+1:ℕ):ℕ∞ω))
  exact contDiffAt_const.sub (((hd.clm_apply contDiffAt_const).div
    (hd.clm_apply h) (grad_dir_pos hn).ne').smul h)

lemma correction_c (hq : ContDiffAt ℝ (n+2:ℕ) f x) (hn : gradient f x ≠ 0)
    (hF : ContDiffAt ℝ (n+1:ℕ) F x) :
    ContDiffAt ℝ (n:ℕ∞ω) (correction f F) x := by
  have h₁ := hq.gradient_right
    (show ((n+1:ℕ):ℕ∞ω)+1 ≤ ((n+2:ℕ):ℕ∞ω) by exact_mod_cast le_refl (n+2))
  have hle : (n:ℕ∞ω) ≤ ((n+1:ℕ):ℕ∞ω) := by exact_mod_cast Nat.le_succ n
  have h₂ := h₁.of_le hle
  have h₃ := hq.fderiv_right (show (n:ℕ∞ω)+1 ≤ ((n+2:ℕ):ℕ∞ω) by
    rw [← Nat.cast_one,← Nat.cast_add]; exact_mod_cast Nat.le_succ (n+1))
  exact (hF.of_le hle).add ((hq.of_le (by exact_mod_cast Nat.le_add_right n 2)).smul
    (((h₃.clm_apply h₂).inv (grad_dir_pos hn).ne').smul
      ((((h₁.fderiv_right (by simp)).clm_apply (hF.of_le hle))).sub
        ((hF.fderiv_right (by simp)).clm_apply h₂))))

lemma lift (hd : Geometry d) (hx : x ∈ frontier d.Ω)
    (hq : ContDiffAt ℝ ∞ f x) (hn : gradient f x ≠ 0)
    (hs : ∀ᶠ y in 𝓝 x, y ∈ d.Ω ↔ f y < 0)
    (ht : fderiv ℝ f x v = 0) (n : ℕ) :
    ∃ F : E N → E N, ContDiff ℝ (n+3:ℕ) F ∧ F x = v ∧
      ∀ g, ClassicalField d g → Neumann d (act F g) := by
  have h₁ := (hq.of_le (show ((n+5:ℕ):ℕ∞ω) ≤ ∞ by simp)).eventually ((show ∀ k : ℕ, (k:ℕ∞ω) ≠ ∞ by simp) _)
  have h₂ := (hq.gradient_right (by simp : (1:ℕ∞ω)+1 ≤ ∞)).continuousAt.eventually_ne hn
  obtain ⟨b,hb,hb',hc⟩ := localize (h₁.and (h₂.and hs.eventually_nhds))
  let Y := fun y => b y • project f v y
  let F := correction f Y
  have h₃ (y) (hy : y ∈ tsupport b) : ContDiffAt ℝ (n+4:ℕ) Y y :=
    (hb.contDiffAt.of_le (by simp)).smul (project_c (hc y hy).1 (hc y hy).2.1 v)
  have h₄ (y) (hy : y ∉ tsupport b) : F =ᶠ[𝓝 y] 0 := by
    have hY : Y =ᶠ[𝓝 y] 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
      simp [Y,hz]
    filter_upwards [hY,hY.fderiv (𝕜 := ℝ)] with z hz hz'
    simp [F,correction,hz,hz']
  have h₅ : ContDiff ℝ (n+3:ℕ) F := by
    refine contDiff_iff_contDiffAt.mpr fun y => ?_
    by_cases hy : y ∈ tsupport b
    · exact correction_c (hc y hy).1 (hc y hy).2.1 (h₃ _ hy)
    · exact (show ContDiffAt ℝ (n+3:ℕ) (0 : E N → E N) y from
        contDiffAt_const).congr_of_eventuallyEq (h₄ y hy)
  refine ⟨F,h₅,?_,fun g hg y hy w hw => ?_⟩
  · simp [F,correction,Y,project,ht,boundary_zero hd hx hq.continuousAt hs,hb'.eq_of_nhds]
  by_cases h : y ∈ tsupport b
  · obtain ⟨hq',hn',hs'⟩ := hc y h
    have hq₂ : ContDiffAt ℝ 2 f y := hq'.of_le (by norm_cast; omega)
    have hz := boundary_zero hd hy hq'.continuousAt hs'
    have he : F y = Y y := by simp [F,correction,hz]
    refine preserve_at hd hg hy hq₂ hn' hs' (h₅.differentiable (by simp) y) ?_ ?_ hw
    · rw [he]
      simp [Y,project,map_smul,div_mul_cancel₀ _ (grad_dir_pos hn').ne']
    · rw [he]
      exact correction_at (hq'.of_le (by norm_cast; omega)) hz hn' ((h₃ y h).of_le (by norm_cast; omega))
  · have hh : act F g =ᶠ[𝓝 y] 0 := (h₄ y h).mono fun z hz => by simp [act,hz]
    simp [hh.fderiv_eq]

end Corner.Up
