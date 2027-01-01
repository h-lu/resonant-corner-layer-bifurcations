module
public import Resonant.Ripple.Gram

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


lemma normalize (hv : Calibrated v) (l r : ℝ → ℂ) :
    bracket (tensor v.φ l) (tensor v.φ r) = Carrier.pair l r := by
  rw [Carrier.separated,show (fun z => v.φ z * v.φ z) = (fun z => v.φ z ^ 2)
    from funext fun _ => (sq _).symm,hv.mode.2.2.1,Complex.ofReal_one,one_mul]

lemma mass_one (hv : Calibrated v) (q : Window v M) :
    bracket (q.mode (ground v)) (q.mode (ground v)) = 1 := by
  change bracket (tensor v.φ q.spinor) (tensor v.φ q.spinor) = 1
  rw [normalize hv,Carrier.self (F := fun _ => 1) (fun x => by rw [q.unit,one_pow])]
  simp [avg,Meridian.positive.ne']

lemma conjugated (q : Window v M) :
    star (q.mode (ground v)) = tensor v.φ (star q.spinor) := by
  funext z x
  simp [Window.mode,ground,toWave,row,tensor,axial,angular]

lemma unbounded (hv : Calibrated v) (hm : ModelSmooth M) :
    Tendsto (fun q : Window v M => (q.n:ℝ)) (limit v M) atTop := by
  refine tendsto_atTop.2 fun a => ?_
  have hh : Tendsto (fun q : Window v M => q.h*M.ρ*a) (limit v M) (𝓝 0) := by
    simpa using (tends (v := v) (M := M) |>.mul_const M.ρ |>.mul_const a)
  filter_upwards [hh.eventually (gt_mem_nhds (Passage.pos_low hv.2.2.2.2.1))] with q hq
  exact le_of_mul_le_mul_left (hq.le.trans q.band.1) (mul_pos q.pos hm.1)

lemma mixed (hv : Calibrated v) (hm : ModelSmooth M) (hb : Envelope.Smooth (betaZero v M)) :
    ∀ᶠ q in limit v M, ‖bracket (q.mode (ground v)) (star (q.mode (ground v)))‖ ≤ 1/32 := by
  obtain ⟨C,hC,h⟩ := tone hv hm hb
  filter_upwards [(unbounded hv hm).eventually (eventually_ge_atTop (64*C^2))] with q hq
  rw [conjugated]
  change ‖bracket (tensor v.φ q.spinor) (tensor v.φ (star q.spinor))‖ ≤ _
  rw [normalize hv]
  have he := Carrier.cross (h q) (h q).star
  rw [abs_of_nonpos (by simp : -(q.n:ℝ)-q.n ≤ 0)] at he
  by_contra! ha
  have hn : 0 < (q.n:ℝ) := lt_of_lt_of_le (by positivity) hq
  linarith only [he,hq,mul_lt_mul_of_pos_left ha hn]


end Corner.Ripple
