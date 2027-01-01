module
public import Resonant.Outside.Solve

/-! Small boundary corrections with prescribed normal derivative.
Each local defining function is used only on a region on which it
is known to be regular to the required finite order. -/
@[expose] public noncomputable section
namespace Corner.Outside
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical
open scoped ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
variable {N : ℕ} {d : Data N} {hd : Geometry d} {h : ℝ} {u v : Field N}
variable {z w : Space hd} {F : Field N}
set_option maxHeartbeats 900000
open Nonlinear
variable {c C : ℝ} {U : Field N}
variable {x y : E N} {K R : ℝ}
variable {f g m : Field N} {η : ℝ} {a e : E N}

lemma zero_trace (hd : Geometry d) (hx : x ∈ frontier d.Ω)
    (hf : ContinuousAt f x) (hs : ∀ᶠ y in 𝓝 x, y ∈ d.Ω ↔ f y < 0) :
    f x = 0 := by
  have hh := hx
  rw [hd.isOpen.frontier_eq] at hh
  refine le_antisymm ?_ (not_lt.mp (mt hs.self_of_nhds.mpr hh.2))
  by_contra! hp
  obtain ⟨y,hy,hy',hy''⟩ := ((mem_closure_iff_frequently.mp hh.1).and_eventually
    (hs.and (hf.eventually (Ioi_mem_nhds hp)))).exists
  exact (hy'.mp hy).not_ge (le_of_lt hy'')

lemma normal_eq (hf : DifferentiableAt ℝ f x) (hz : f x = 0)
    (hn : gradient f x ≠ 0) (hs : ∀ᶠ y in 𝓝 x, y ∈ d.Ω ↔ f y < 0)
    (he : Outward d.Ω x e) (hv : fderiv ℝ v x (gradient f x) = 0) :
    fderiv ℝ v x e = 0 := by
  obtain ⟨g,hg,hg₀,_,hg',rfl⟩ := he
  rw [map_smul,← inner_gradient_left,real_inner_comm,inner_gradient_left,smul_eq_mul]
  rw [same_tangent (hg.differentiableAt (by simp)) hf hg₀ hz hn
    ((hg'.and hs).mono fun _ h => h.1.symm.trans h.2) (v := gradient v x) ?_,mul_zero]
  rw [← inner_gradient_left,real_inner_comm,inner_gradient_left,hv]

def ratio (f u : Field N) (y : E N) := fderiv ℝ u y (gradient f y) /
    fderiv ℝ f y (gradient f y)

lemma ratio_reg (hf : ContDiffAt ℝ 3 f x) (hu : ContDiffAt ℝ 3 u x) (hn : gradient f x ≠ 0) :
    ContDiffAt ℝ 2 (ratio f u) x := by
  have hg : ContDiffAt ℝ 2 (gradient f) x := smooth_grad hf
  exact ((hu.fderiv_right (by decide : (2:ℕ∞ω)+1 ≤ 3)).clm_apply hg).div
    ((hf.fderiv_right (by decide : (2:ℕ∞ω)+1 ≤ 3)).clm_apply hg) (grad_dir_pos hn).ne'

lemma correct_deriv (hd : Geometry d) (hx : x ∈ frontier d.Ω)
    (hf : ContDiffAt ℝ 3 f x) (hu : ContDiffAt ℝ 3 u x) (hn : gradient f x ≠ 0)
    (hs : ∀ᶠ y in 𝓝 x, y ∈ d.Ω ↔ f y < 0) :
    (f * ratio f u) x = 0 ∧
    ∀ e, Outward d.Ω x e → fderiv ℝ (f * ratio f u) x e = fderiv ℝ u x e := by
  have hz := zero_trace hd hx hf.continuousAt hs
  have hfg := hf.differentiableAt (by decide)
  have hrg := (ratio_reg hf hu hn).differentiableAt (by decide)
  refine ⟨by simp [hz],fun e he => ?_⟩
  have heq := normal_eq (v := f * ratio f u - u) hfg hz hn hs he
  simp only [fderiv_sub (hfg.mul hrg) (hu.differentiableAt (by decide)),sub_apply,
    sub_eq_zero] at heq
  apply heq
  rw [fderiv_mul hfg hrg,hz,zero_smul,zero_add,smul_apply,smul_eq_mul]
  exact div_mul_cancel₀ _ (grad_dir_pos hn).ne'

lemma local_correct (hd : Geometry d) (ha : a ∈ frontier d.Ω) (hu : Smooth d.closed u)
    (he : 0 < η) :
    ∃ g : Field N, ∀ᶠ x in 𝓝 a, ContDiffAt ℝ 2 g x ∧ |g x| < η*|d.q x| ∧
      (x ∈ frontier d.Ω → g x = 0 ∧
        ∀ e, Outward d.Ω x e → fderiv ℝ g x e = fderiv ℝ u x e) := by
  obtain ⟨v,f,hf,hz,hn,hs,_⟩ := hd.domain.2.2.2 a ha
  have ha' := frontier_subset_closure ha
  have hq : d.q a ≠ 0 := by
    rw [hd.isOpen.frontier_eq] at ha
    exact fun he => ha.2 (hd.surface_subset ⟨ha',he⟩)
  have hf' : ContDiffAt ℝ 3 f a := hf.of_le (by simp)
  have hu' : ContDiffAt ℝ 3 u a := (hu _ ha').of_le (by simp)
  have hg : ContDiffAt ℝ 2 (f * ratio f u) a :=
    (hf'.of_le (by decide)).mul (ratio_reg hf' hu' hn)
  have hc : ContinuousAt (gradient f) a := (smooth_grad (k := 2) hf').continuousAt
  have hb : |(f * ratio f u) a| < η*|d.q a| := by
    simp only [Pi.mul_apply,hz,zero_mul,abs_zero]
    exact mul_pos he (abs_pos.mpr hq)
  refine ⟨f * ratio f u,?_⟩
  filter_upwards [hg.eventually (by decide),hg.continuousAt.abs.eventually_lt
    (continuousAt_const.mul (hd.gap_smooth a ha').continuousAt.abs) hb,
    hf'.eventually (by decide),hu'.eventually (by decide),
    hc.eventually_ne hn, eventually_eventually_nhds.mpr hs] with x h h' hf hu hn hs
  exact ⟨h,h',fun hx => correct_deriv hd hx hf hu hn hs⟩

end Corner.Outside
