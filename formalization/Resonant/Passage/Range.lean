module
public import Resonant.Passage.Mass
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

lemma abs_squeeze {f g : ℕ → ℝ} (hg : Tendsto g atTop (𝓝 0))
    (hf : ∀ᶠ i in atTop, |f i - a| ≤ g i) : Tendsto f atTop (𝓝 a) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (by simpa only [Real.norm_eq_abs] using hf) hg

lemma alpha_range (hd : Geometry d) (hl : Label d D) (hne : D.Nonempty)
    (he : CompressedEstimate v d D U) (hh : Down H) (ht : Tendsto l atTop (𝓝 0))
    (hm : ∀ᶠ i in atTop, Mode d (H i) (U (H i)) (l i) (Ψ i))
    (hs : Tendsto (fun i => speedForm d U (H i) (Ψ i)/2) atTop (𝓝 a)) :
    AlphaRange v d D a := by
  obtain ⟨χ,_,c,hc,C,_,hk⟩ := he
  obtain ⟨x,hx,hmin⟩ := (Locality.label_compact hd hl).exists_isMinOn hne (alpha_cont v hd hl)
  obtain ⟨y,hy,hmax⟩ := (Locality.label_compact hd hl).exists_isMaxOn hne (alpha_cont v hd hl)
  let f := fun i => compressed v d χ (H i) (Ψ i)
  let m := fun i => surfacePair D (f i) (f i)
  let q := fun i => ∫ z in D, (alpha v d z + l i)*(f i z)^2 ∂area N
  have hH := tendsto_nhdsWithin_iff.mpr
    (show Tendsto H atTop (𝓝 0) ∧ ∀ᶠ i in atTop, H i ∈ Ioi 0 from
      ⟨hh.2.2,Eventually.of_forall hh.1⟩)
  have hq : ∀ᶠ i in atTop, |m i - 1| ≤ C * H i ^ 2 ∧
      |speedForm d U (H i) (Ψ i) - 2*q i| ≤ C*H i := by
    filter_upwards [hm,hH.eventually hk,ht.abs.eventually
      (Iic_mem_nhds (show |(0:ℝ)| < c by simpa))] with i hi hj ha
    exact hj _ ha _ hi
  have hM : Tendsto m atTop (𝓝 1) :=
    abs_squeeze (by simpa using (hh.2.2.pow 2).const_mul C) (hq.mono fun _ hi => hi.1)
  have hE : Tendsto (fun i => speedForm d U (H i) (Ψ i) - 2*q i) atTop (𝓝 0) :=
    abs_squeeze (by simpa using hh.2.2.const_mul C)
      (hq.mono fun _ hi => by rw [sub_zero]; exact hi.2)
  have hQ : Tendsto q atTop (𝓝 a) := by
    have h := hs.sub (hE.div_const 2)
    simp only [zero_div,sub_zero] at h
    exact h.congr (fun i => by ring)
  have hI : ∀ᶠ i in atTop, q i ∈
      Icc ((alpha v d x + l i)*m i) ((alpha v d y + l i)*m i) := by
    filter_upwards [hM.eventually (lt_mem_nhds zero_lt_one)] with i hi
    exact sandwich (f := f i) hd hl hmin hmax hi _
  have hin (z) : Tendsto (fun i => (alpha v d z + l i)*m i) atTop (𝓝 (alpha v d z)) := by
    simpa using (ht.const_add (alpha v d z)).mul hM
  exact ⟨⟨x,hx,le_of_tendsto_of_tendsto (hin x) hQ (hI.mono fun _ hi => hi.1)⟩,
    ⟨y,hy,le_of_tendsto_of_tendsto hQ (hin y) (hI.mono fun _ hi => hi.2)⟩⟩


end Corner.Passage
