module
public import Resonant.Flatten.Laplacian
public import Resonant.Flatten.Transfer

/-! A local C² extension and the classical Neumann identity at any R2
outward normal. No coordinate chart or spectral data are assumed. -/
public noncomputable section
namespace Corner.Flatten
open MeasureTheory Set Filter Topology Metric TopologicalSpace TauCeti Elliptic
open scoped RealInnerProductSpace ContDiff NNReal Distributions
set_option autoImplicit false
variable {N : ℕ} {e x y v : E N} {r : ℝ}
open TauCeti.PDE
variable {O : Opens (E N)} {u : W O} {V : Field N} {a : E N}

lemma boundary_extension (hN : 0 < N) (hv : Outward O a v)
    (hV : ContDiffAt ℝ 1 V a)
    (hu : ∀ w : W O, energyFormH1 (fun _ => 1) 0 V u w = 0)
    (hc : ContDiffOn ℝ 2 (precise u) (O : Set (E N)))
    (hp : ∀ x ∈ O, Lap (precise u) x = V x * precise u x) :
    ∃ g : Field N, ContDiffAt ℝ 2 g a ∧
      (∀ᶠ y in 𝓝 a, y ∈ O → g y = precise u y) ∧ fderiv ℝ g a v = 0 := by
  obtain ⟨r,hr,F,Φ,h0,hF,c,p,hV'⟩ := local_chart hv hV
  obtain ⟨z,hz,ha⟩ := c.half_transfer hu
  obtain ⟨w,hw,hg,ht,hf,he⟩ := regular_reflection hN p hz (half_lt_self hr) ha
    (hc.continuousOn.comp (c.Φ_cont.mono inter_subset_left) c.maps)
  have c' := c.mono (half_le_self hr.le)
  have hreg := c'.reflected_classical O.isOpen (hV'.mono (ball_subset_ball (half_le_self hr.le)))
    hc hp hw hg ht hf he
  have hb : (0 : E N) ∈ ball 0 (r/2) := mem_ball_self (half_pos hr)
  have hz' : F a = 0 := h0 ▸ (c'.inv hb)
  have hh := hreg.contDiffAt (isOpen_ball.mem_nhds hb)
  have hh' : ContDiffAt ℝ 2 (precise w) (F a) := by rwa [hz']
  have hd : ContDiffAt ℝ 2 F a :=
    h0 ▸ (c'.forward 0 (ball_subset_closedBall hb)).of_le (by decide)
  refine ⟨precise w ∘ F,hh'.comp a hd,?_,?_⟩
  · have hm : a ∈ Φ '' ball 0 (r/2) := ⟨0,hb,h0⟩
    filter_upwards [c'.open_image.mem_nhds hm] with y hy h
    obtain ⟨x,hx,rfl⟩ := hy
    rw [Function.comp_apply,c'.inv hx,he (show x ∈ upper (-v) (r/2) from ⟨hx,(c'.inside x hx).mp h⟩)]
    rfl
  · have hn := hf.normal c'.unit (hh.of_le (by decide)) hb (map_zero _)
    rw [D,map_neg,neg_eq_zero] at hn
    rw [((hh'.differentiableAt (by decide)).hasFDerivAt.comp a hF).fderiv,hz']
    exact hn

end Corner.Flatten
