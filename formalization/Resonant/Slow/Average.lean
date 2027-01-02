module
public import Resonant.Slow.Result

@[expose] public noncomputable section
namespace Corner.Slow
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 400000
open Physical Outside NormalODE RefBuild
variable {N : ℕ} {d : Data N} {D K O S : Set (E N)} {v : Normal} {U V : Family N}
  {x y z : E N} {ψ f g : Field N} {χ η w : Line} {a b c r s t h C ε : ℝ}
  {H l : ℕ → ℝ} {Ψ : ℕ → Field N} {L γ ρ d₀ J₂ : ℝ}
  {p : Pulses N} {T : Collar d} {i k n j : ℕ} {m : ℤ}
  {W Y : Coeff N} {F G Z₀ : E N → Line} {M : Annulus.Frame d D ρ}
variable {B Z₁ : Coeff N}

open Velocity

lemma Rapid.normal (hf : Rapid (region T) K F) (hd : Geometry d) :
    ∃ C > 0, ∀ y ∈ d.surface, ∀ r, |r| ≤ d.r₀ → ∀ h > 0,
      |sample T.ρ h F (d.atR y r) - F y (r/h)| ≤ h*C := by
  have hu := via_both hd (hf.decay (-1))
  have hv : Both (chart T) 0 (time (E N × ℝ) * peel (via T F)) :=
    (panel_time T).mul (peel_both hu) (chart_open T)
  obtain ⟨C,hC,hb⟩ := hv.bound.weight (panel_chart hd T) (panel_compact hd)
  refine ⟨C,hC,fun y hy r hr h hh => ?_⟩
  have hp := on_panel hy hr
  have he := peel_eq hu.reg (chart_star T) (panel_chart hd T hp) (r/h)
  rw [via_value hd T hy,via_value hd T hy,show d.atR y 0 = y by simp [Data.atR]] at he
  have ha : |r/h * peel (via T F) (y,r) (r/h)| ≤ C := by
    simpa only [Pi.mul_apply,time,zpow_zero,mul_one] using hb _ hp (r/h)
  rw [sample,(T.inverse _ hy r (hr.trans_lt T.radius)).1,he,add_sub_cancel_left]
  have hi := mul_le_mul_of_nonneg_left ha hh.le
  rw [← abs_of_pos hh,← abs_mul,abs_of_pos hh,← mul_assoc,mul_div_cancel₀ _ hh.ne'] at hi
  exact hi

lemma SeriesBound.matching (hy : SeriesBound T K Y) (q : Patch d D T K)
    (hne : D.Nonempty) (he : ∀ y ∈ D, Y 0 y = push (Zoom.root d y) w) (n : ℕ) :
    ∃ C > 0, (∀ t, |w t| ≤ C) ∧ ∀ h ∈ Ioc (0:ℝ) 1,
      PulsePrep.Matches d D w (d.r₀/2) C h (innerSum T.ρ Y n h) := by
  obtain ⟨c,hc,h₁⟩ := (hy 0).bound q
  obtain ⟨a,ha,h₂⟩ := (hy 0).normal q.geo
  obtain ⟨b,hb,h₃⟩ := hy.lead q n
  obtain ⟨e,hE,h₄⟩ := hy.uniform q n
  refine ⟨max (max c e) (b+a),by positivity,?_,fun h hh => ?_⟩
  · obtain ⟨y,hy⟩ := hne
    intro t
    have hp := root_pos q.geo (q.label.1 hy)
    have h := h₁ y (t/Zoom.root d y)
    rw [he _ hy,push,mul_div_cancel₀ _ hp.ne'] at h
    exact h.trans ((le_max_left ..).trans (le_max_left ..))
  refine ⟨(hy.smooth q n h).continuous.continuousOn,fun x _ => ?_,fun y hy' t ht => ?_⟩
  · have hh' : |innerSum T.ρ Y n h x| ≤ e := by simpa using h₄ _ hh x trivial
    exact hh'.trans ((le_max_right ..).trans (le_max_left ..))
  let r := width d h y*t
  have hp := root_pos q.geo (q.label.1 hy')
  have hz : Zoom.root d y * (r/h) = t := by
    have ht' := hh.1
    unfold r width
    field_simp
  have hk : |r| ≤ d.r₀ := ht.trans (half_le_self q.geo.tube.1.le)
  have hu := h₂ _ (q.label.1 hy') _ hk h hh.1
  rw [he y hy',push,hz] at hu
  have hj := h₃ h hh (d.atR y r) trivial
  rw [pow_one,mul_comm b] at hj
  refine (abs_sub_le _ (sample T.ρ h (Y 0) (d.atR y r)) _).trans ((add_le_add hj hu).trans ?_)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (le_max_right ..) hh.1.le



theorem SeriesBound.average (hy : SeriesBound T K Y) (q : Patch d D T K)
    (hv : Calibrated v) (hu : Reference v d D U)
    (hne : D.Nonempty) (he : ∀ y ∈ D, Y 0 y = push (Zoom.root d y) w)
    (hw : PulsePrep.Mean v w J₂) (hs : Annulus.Start d U H l Ψ L γ) (n : ℕ) :
    Tendsto (fun i => PulsePrep.meanSq d (innerSum T.ρ Y n (H i)) (Ψ i)) atTop (𝓝 J₂) := by
  obtain ⟨_,_,hf,hb⟩ := hy.matching q hne he n
  have hr : d.r₀/2 ∈ Ioo 0 d.r₀ := ⟨half_pos q.geo.tube.1,half_lt_self q.geo.tube.1⟩
  obtain ⟨a,ha,C,hC,hc⟩ := PulsePrep.uniform hv q.geo q.label hu hr hw hf
  apply Passage.abs_squeeze (g := fun i => C * H i) (by simpa using hs.down.2.2.const_mul C)
  filter_upwards [(FiniteMean.center_limit hs.down).eventually (hc.and small),hs.mode,
    PulsePrep.nearby hs.down hs.flat,hs.down.2.2.eventually (gt_mem_nhds ha)] with i hi hm ht hz
  exact hi.1 _ (hb _ ⟨hi.2.1,hi.2.2.le⟩) _ (ht.trans (le_of_lt hz)) _ hm.1


end Corner.Slow
