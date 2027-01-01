module
public import Resonant.Ripple.Mixed

@[expose] public noncomputable section
namespace Corner.Ripple
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {M : Cylinder} {v : Normal} {L : Levels}
  {u w f g : Wave} {y y' : H} {r s : graph S.A} {a h t b c C : ℝ}
  {i j : Axis} {p : Plane} {z x : ℝ} {G : Axis → Wave} {α β : ℂ}
open Carrier
variable {ι : Type} {F G₀ : ι → Wave} {d e : ι → ℂ} {l : ℝ → ℂ}
variable {q : Window v M} {U V : ℝ → Line} {m : ℕ}
open Envelope
variable {A₀ B₀ : Window v M → Wave}


theorem close (hv : Calibrated v) (hm : ModelSmooth M) (hc : Corrections v M U V) :
    ∃ C > 0, ∀ q : Window v M, Flux.Major (q.wave U V - q.mode (ground v)) (C*q.h) := by
  obtain ⟨C,hC,h⟩ := (FiniteWaves.scale time_limit (adjust_finite hv hm hc)).phase_bound Window.unit
  refine ⟨C,hC,fun q => ?_⟩
  rw [Window.wave,Window.amp,Window.mode,Window.mode,add_mul,add_sub_cancel_left,
    smul_mul_assoc,mul_smul]
  intro z x
  simp only [Pi.smul_apply,smul_eq_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg q.pos.le]
  rw [mul_left_comm,mul_comm C]
  have ht := h q z x
  simp only [smul_mul_assoc,Pi.smul_apply,smul_eq_mul,norm_mul,Complex.norm_real] at ht
  exact mul_le_mul_of_nonneg_left ht q.pos.le

theorem gram (hv : Calibrated v) (hm : ModelSmooth M) (hc : Corrections v M U V) (S : Scale) :
    ∀ᶠ q in limit v M, Duo.Independent (Meridian.lift S (wave_ok hv hm hc q))
      (Meridian.lift S (star_rapid (wave_ok hv hm hc q))) (period/2) := by
  obtain ⟨C,hC,h⟩ := close hv hm hc
  have ht : Tendsto (fun q : Window v M => C*q.h*Flux.baseSize) (limit v M) (𝓝 0) := by
    simpa using ((tends (v := v) (M := M)).const_mul C).mul_const Flux.baseSize
  filter_upwards [mixed hv hm hc.beta,ht.eventually
    (gt_mem_nhds (div_pos (Real.sqrt_pos.mpr Meridian.positive) (show (0:ℝ) < 32 by norm_num)))]
    with q he hh
  exact independent S (q.mode_rapid hc.beta (ground_ok hv)) (wave_ok hv hm hc q) (mass_one hv q)
    he (h q) hh.le

theorem uniform (hv : Calibrated v) (hm : ModelSmooth M) (hs : S.L.potential = v.lower)
    (hf : Symbolic 2 (Envelope.first M)) (he : ∀ i j, Shear.Expansion S M i j) :
    Duo.Uniform v M S := by
  obtain ⟨U,V,hc⟩ := corrections hv hm hf
  obtain ⟨C,hC,h⟩ := trial hv hm hc hf he
  have hj := gram hv hm hc S
  rw [limit,eventually_comap] at hj h
  refine ⟨period/2,half_pos Meridian.positive,Flux.errorFactor M*C,mul_pos (Flux.factor_pos hm) hC,?_⟩
  filter_upwards [h,hj,Strip.valid hm,eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds one_pos)]
    with h h₁ h₂ hd hl t n hn
  let q : Window v M := ⟨h,t,n,hd.hp,hl.le,hn⟩
  rw [mul_assoc]
  exact (h₁ q rfl).pair (h₁ q rfl).conjugate hv hs hm hd t.2 (h₂ q rfl)


end Corner.Ripple
