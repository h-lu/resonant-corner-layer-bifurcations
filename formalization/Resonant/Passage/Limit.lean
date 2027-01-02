module
public import Resonant.Passage.Range
public import Resonant.FiniteMean.Freeze
@[expose] public noncomputable section
namespace Corner.Passage
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Crossing
variable {N : ℕ} {d : Data N} {D : Set (E N)} {v : Normal} {U : Family N}
  {x y : E N} {ψ f : Field N} {χ : Line} {a b c r s t h C ε : ℝ}
  {H l : ℕ → ℝ} {Ψ : ℕ → Field N} {L γ : ℝ}
open Annulus FiniteMean
variable {p : Pulses N} {ρ d₀ J₂ : ℝ} {χ₁ χ₂ : Line} {Y : Set (Field N)} {V : Family N}

lemma flat_limit (hh : Down H) (hf : SeqFlat H l) : Tendsto l atTop (𝓝 0) := by
  obtain ⟨C,_,he⟩ := hf 1 one_pos
  refine abs_squeeze (g := fun i => C*H i) (by simpa using hh.2.2.const_mul C) ?_
  simpa only [sub_zero,Real.rpow_one] using he

def RateLimit (d : Data N) (U : Family N) (H : ℕ → ℝ) (Ψ : ℕ → Field N) (a : ℝ) :=
  Tendsto (fun i => speedForm d U (H i) (Ψ i)/2) atTop (𝓝 a)

lemma select_speed (hv : Calibrated v) (hd : Geometry d) (hl : Label d D)
    (hne : D.Nonempty) (hu : Reference v d D U) (h : Start d U H l Ψ L γ) :
    ∃ a > 0, ∃ I : ℕ → ℕ, StrictMono I ∧ Start d U (H ∘ I) (l ∘ I) (Ψ ∘ I) L γ ∧
      RateLimit d U (H ∘ I) (Ψ ∘ I) a ∧
      (CompressedEstimate v d D U → AlphaRange v d D a) := by
  obtain ⟨c,hc,hv'⟩ := Concentration.positive hd hv hl hu
  obtain ⟨C,_,hC⟩ := Virial.speed_upper hd hu
  have ht := flat_limit h.down h.flat
  have hb : ∀ᶠ i in atTop, speedForm d U (H i) (Ψ i)/2 ∈ Icc (c/2) (C/2) := by
    filter_upwards [(center_limit h.down).eventually (hv'.and hC), h.mode,
      ht.abs.eventually (Iic_mem_nhds (show |(0:ℝ)| < min c 1 by rw [abs_zero]; exact lt_min hc zero_lt_one))] with i hi hm he
    exact ⟨div_le_div_of_nonneg_right (hi.1 _ (he.trans (min_le_left ..)) _ hm.1) zero_le_two,
      div_le_div_of_nonneg_right (hi.2 _ (he.trans (min_le_right ..)) _ hm.1) zero_le_two⟩
  obtain ⟨a,ha,I,hI,he⟩ := isCompact_Icc.tendsto_subseq' hb.frequently
  have h' : Start d U (H ∘ I) (l ∘ I) (Ψ ∘ I) L γ :=
    ⟨subseq_down h.down hI,h.pos,h.gamma,subseq_flat hI h.flat,hI.tendsto_atTop.eventually h.mode⟩
  exact ⟨a,(half_pos hc).trans_le ha.1,I,hI,h',he,fun hp =>
    alpha_range (Ψ := Ψ ∘ I) hd hl hne hp h'.down (ht.comp hI.tendsto_atTop)
      (h'.mode.mono fun _ hi => hi.1) he⟩


end Corner.Passage
