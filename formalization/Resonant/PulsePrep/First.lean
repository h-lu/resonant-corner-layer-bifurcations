module
import Resonant.Locality.Interior
public import Resonant.PulsePrep.Control

@[expose] public noncomputable section
namespace Corner.PulsePrep
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Outside Annulus FiniteMean Passage Compression Velocity
variable {N : ℕ} {d : Data N} {D : Set (E N)} {v : Normal} {U V : Family N}
  {x y z : E N} {ψ f g : Field N} {χ η χ₁ χ₂ G F : Line} {a b c r s t h C ε : ℝ}
  {H l : ℕ → ℝ} {Ψ : ℕ → Field N} {L γ ρ d₀ J₂ : ℝ} {Y : Set (Field N)}
  {p : Pulses N} {A₀ W : Past N} {T : Collar d} {B K M R δ : ℝ} {i k n j : ℕ}
variable {A : Frame d D ρ} {u : Field N} {P : Coeff N} {α β : ℝ}

lemma nearby (hh : Down H) (hf : SeqFlat H l) : ∀ᶠ i in atTop, |l i| ≤ H i := by
  obtain ⟨C,_,hc⟩ := hf 2 (by norm_num)
  have ht : Tendsto (fun i => C*H i) atTop (𝓝 0) := by simpa using hh.2.2.const_mul C
  filter_upwards [hc,ht.eventually (gt_mem_nhds zero_lt_one)] with i hi he
  rw [Real.rpow_two] at hi
  refine hi.trans ?_
  rw [sq,← mul_assoc]
  exact mul_le_of_le_one_left (hh.1 i).le (le_of_lt he)

theorem fast_limit (hv : Calibrated v) (hd : Geometry d) (hl : Label d D)
    (A : Frame d D ρ) (hu : Reference v d D U) (ht : PulseTests v χ₁ χ₂ d₀ J₂)
    (hs : Start d U H l Ψ L γ) :
    ∃ C > 0, ∀ᶠ i in atTop,
      |Pairing d (Ψ i) (fast (H i) (A.first χ₁ (H i) (Ψ i))) - d₀| ≤ C*H i := by
  obtain ⟨_,hw⟩ := hs.wave hv hd hl hu
  obtain ⟨K,hK,hf⟩ := direct_matches hv hd hl A hu ht
  have hr : ρ ∈ Ioo 0 d.r₀ := ⟨A.inner.start,A.inner.lt.trans A.inner.stop⟩
  obtain ⟨c,hc,C,hC,he⟩ := uniform hv hd hl hu hr (profile_mean hv ht) hK
  have hh := center_limit hs.down
  refine ⟨C,hC,?_⟩
  filter_upwards [hh.eventually (hf.and (he.and (Zoom.smoothN hu.1))),
    hs.mode,hw.reg.int,nearby hs.down hs.flat,hs.down.2.2.eventually (gt_mem_nhds hc)]
    with i hi hm hψ hz hc'
  have hh' := hs.down.1 i
  rw [fast_eq hd hh' hi.2.2.1 hm.1 (first_classical hd hl A (ht.1 _ (by simp)).1 _ hψ)]
  exact hi.2.1 _ (hi.1 _ hz) _ (hz.trans (le_of_lt hc')) _ hm.1

theorem Stage.direct_response (q : Stage v d D U V γ ρ Y p a d₀ J₂ A₀ W)
    (hv : Calibrated v) (hd : Geometry d) (hl : Label d D)
    (hu : Reference v d D U) (hL : 0 < p.L) (hγ : 0 < γ) :
    Tendsto (fun i => Pairing d (p.Ψ i) (fast (p.H i) (p.e i))) atTop (𝓝 d₀) := by
  obtain ⟨A,he,_⟩ := q.trials
  obtain ⟨_,hs⟩ := q.start hL hγ
  obtain ⟨C,_,hc⟩ := fast_limit hv hd hl A hu q.tests hs
  apply abs_squeeze (g := fun i => C*p.H i) (by simpa using hs.down.2.2.const_mul C)
  simpa only [he] using hc


end Corner.PulsePrep
