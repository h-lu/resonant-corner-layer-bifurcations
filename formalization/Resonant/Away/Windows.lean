module
public import Resonant.Away.Length
public import Resonant.Away.Selection

@[expose] public noncomputable section
namespace Corner.Away
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
variable {U : Family N} {D' : Set (E N)} {a L' : ℝ} {V₀ : Normal}
variable {M : ℕ} {θ : ℝ} {P' : Set (E N) → Family N}


def WindowBound (d : Data N) (U : Family N) :=
  ∃ c > 0, ∃ C > 0, ∀ᶠ H in 𝓝[>] (0 : ℝ), ∀ τ ∈ Ioo 0 c,
    volume.real {h ∈ Icc H (2*H) | ∃ l, Level d h (U h) l ∧ |l| ≤ τ} ≤
      C * H ^ (1 - ((N-1 : ℕ) : ℝ)) * τ

def Windows (d : Data N) (P' : Set (E N) → Family N) :=
  ∀ D, Label d D → D.Nonempty → WindowBound d (P' D)

lemma speed_windows (hs : ∀ D, Label d D → D.Nonempty → Speed V₀ d D (P' D)) :
    Windows d P' := by
  intro D hD hn
  obtain ⟨_,_,c,hc,C,hC,_,_,he⟩ := hs D hD hn
  exact ⟨c,hc,C,hC,he⟩

lemma window_length (hw : WindowBound d U) (hL : ((N-1:ℕ) : ℝ) < L') :
    LengthBound {h | Gap d h (U h) (h^L')} (1+L'-((N-1:ℕ) : ℝ)) := by
  obtain ⟨c,hc,C,hC,he⟩ := hw
  have hp : 0 < L' := lt_of_le_of_lt (by positivity) hL
  have hd : Tendsto (fun H : ℝ => (2*H)^L') (𝓝[>] 0) (𝓝 0) := by
    have hh : Tendsto (fun H : ℝ => 2*H) (𝓝[>] 0) (𝓝 0) :=
      (by simpa using (tendsto_id (x := 𝓝 (0:ℝ))).const_mul (2:ℝ) :
        Tendsto (fun H : ℝ => 2*H) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds
    simpa [Real.zero_rpow hp.ne'] using hh.rpow_const (Or.inr hp.le)
  apply from_windows (C := C*2^L') (by linarith) (by positivity)
  filter_upwards [he,eventually_mem_nhdsWithin,hd.eventually (Iio_mem_nhds hc)] with H hh h0 hs
  change 0 < H at h0
  let W := {h ∈ Icc H (2*H) | ∃ l, Level d h (U h) l ∧ |l| ≤ (2*H)^L'}
  have hf : volume W ≠ ⊤ := ne_top_of_le_ne_top (by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top : volume (Icc H (2*H)) ≠ ⊤)
      (measure_mono fun _ hx => hx.1)
  refine (measureReal_mono (s₂ := W) ?_ hf).trans
    ((hh _ ⟨by positivity,hs⟩).trans_eq ?_)
  · rintro h ⟨ht,hg⟩
    change ¬ Gap d h (U h) (h^L') at hg
    unfold Gap at hg
    push Not at hg
    obtain ⟨l,hl,hb⟩ := hg
    exact ⟨ht,l,hl,hb.trans (Real.rpow_le_rpow (h0.le.trans ht.1) ht.2 hp.le)⟩
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) h0.le,
    show 1+L'-((N-1:ℕ):ℝ) = 1-((N-1:ℕ):ℝ)+L' by ring,Real.rpow_add h0]
  ring

lemma off_length (hd : Geometry d) (hw : Windows d P') (hL : ((N-1:ℕ) : ℝ) < L') :
    LengthBound (off d P' L') (1+L'-((N-1:ℕ) : ℝ)) := by
  let : Finite (Labels d) := (Zoom.labels_finite hd).to_subtype
  let G := fun D : Labels d => {h : ℝ | D.val.Nonempty → Gap d h (P' D h) (h^L')}
  have hg (D : Labels d) : LengthBound (G D) (1+L'-((N-1:ℕ) : ℝ)) := by
    by_cases hn : D.val.Nonempty
    · exact (window_length (hw _ D.2 hn) hL).mono
        (Eventually.of_forall fun _ ht _ => ht)
    exact (LengthBound.univ _).mono (Eventually.of_forall fun _ _ h => (hn h).elim)
  refine (LengthBound.all hg).mono (Eventually.of_forall fun h hh D hD hn => ?_)
  exact (show h ∈ G ⟨D,hD⟩ from mem_iInter.mp hh ⟨D,hD⟩) hn


lemma common_flat (hd : Geometry d) (hv : Calibrated V₀)
    (hr : References V₀ d P') (hw : Windows d P') :
    Flat (outsideLength (common d P')) := by
  apply flat_of_lengths
  intro K _
  obtain ⟨n,hn⟩ := exists_nat_gt K
  have hN : ((N-1:ℕ):ℝ) ≤ (N:ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
  have hL : ((N-1:ℕ):ℝ) < order N n := by unfold order; linarith
  refine ⟨_,?_,(off_length hd hw hL).mono ?_⟩
  · unfold order; linarith
  exact (in_stage hd hv hr n).mono fun h hi hh => mem_iUnion.mpr ⟨n,hi hh⟩

lemma conclusions (hd : Geometry d) (hv : Calibrated V₀)
    (hr : References V₀ d P') (hw : Windows d P') :
    GoodSet d P' ∧ PowerTest d P' := by
  refine ⟨good_of_flat hd hv hr (common_flat hd hv hr hw),?_⟩
  intro M θ ho L hL hm
  have hp := lt_of_le_of_lt (show (0:ℝ) ≤ ((N-1:ℕ):ℝ) by positivity) hL
  exact ⟨all_labels hd hv hr ho hp hm,off_length hd hw hL⟩

end Corner.Away
