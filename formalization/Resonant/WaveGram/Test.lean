module
public import Resonant.WaveGram.Cross

@[expose] public noncomputable section
namespace Corner.WaveGram
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open Harmonics Ripple Pencil TransportFlow
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {Z : Peel.Entries} {A : RaySeries.Terms} {e : RaySeries.Shifts} {P : RaySeries.Powers}
  {B D : ℝ → Wave} {Q : Action} {i j n m l : ℕ} {h k C b t a z x : ℝ}
  {f g u w : Wave} {q : Window v M} {X Y : Window v M → Wave}
  {d r : Window v M → ℂ} {I J : Axis} {α β : ℂ}
open Truncated FluxSeries
variable {F G : ℕ → Wave} {U V : ℕ → ℕ → Window v M → ℂ}
variable {c : ℝ} {d₁ : Data 2} {D₁ : Set (Corner.E 2)}


lemma absorb (C : ℝ) (j : ℕ) :
    ∀ᶠ q : Window v M in Ripple.limit v M, C*q.h^(j+2) ≤ q.h^j := by
  have ht : Tendsto (fun q : Window v M => C*q.h^2) (Ripple.limit v M) (𝓝 0) := by
    simpa using ((Ripple.tends (v := v) (M := M)).pow 2).const_mul C
  filter_upwards [ht.eventually (ge_mem_nhds one_pos)] with q hq
  rw [pow_add,mul_left_comm]
  exact mul_le_of_le_one_right (pow_nonneg q.pos.le _) hq

lemma test (H : Development v M S Z A e) (j : ℕ) (hj : 0 < j) :
    ∀ᶠ q in Ripple.limit v M,
      Corner.Orientation.Test (q.mode (ground v)) (FluxSeries.wave A (j+2) q) (q.h^j) ∧
      1/2 ≤ waveNorm (FluxSeries.wave A (j+2) q)^2 := by
  obtain ⟨C,_,h₁⟩ := unit H (j+1)
  obtain ⟨B,_,h₂⟩ := cross H (j+2) (j+2)
  have ht : Tendsto (fun q : Window v M => q.h^j) (Ripple.limit v M) (𝓝 0) := by
    simpa [hj.ne'] using (Ripple.tends (v := v) (M := M)).pow j
  filter_upwards [near H (j+1),absorb (v := v) (M := M) C j,absorb B j,
    ht.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/2))] with q hq hc hb hh
  have ho := (h₁ q).trans hc
  exact ⟨⟨leading H q,Corner.Orientation.unit_norm (leading H q) (mass_one H.calibrated q),
    rapid H _ q,hq,orientation H _ q hq,ho,(h₂ q).trans hb⟩,by linarith [abs_le.mp ho]⟩

def polynomial (v : Normal) (M : Cylinder) (A : RaySeries.Terms) (j : ℕ) (h : ℝ) (n : ℕ) : Wave :=
  Triangular.eval (j+2) (h:ℂ) (fun i => A i (meridianK M h n)) *
    Meridian.angular ((fun x => phase (n*x)) * (phase ∘ Compass.angles v M h n 0))

theorem sequence (H : Development v M S Z A e) (hr : Compass.Ready v M S L ψ c C) :
    Confinement.Sequence v M S L c (polynomial v M A) := by
  intro j hj
  have hh := test H j hj
  obtain ⟨B,hB,h⟩ := RealShift.trial H j
  rw [Ripple.limit,eventually_comap] at hh h
  refine ⟨B,hB,?_⟩
  filter_upwards [hr.bands,hh,h] with h hb hh ht n hn
  let q := hb.1.point hn
  obtain ⟨he,hn'⟩ := hh q rfl
  obtain ⟨a,G,ha,hG⟩ := ht q rfl rfl hn'
  rw [show q.center = waveCompare v M h n 0 from hb.1.center hn] at ha
  exact ⟨he,a,G,ha,hG⟩


end Corner.WaveGram
