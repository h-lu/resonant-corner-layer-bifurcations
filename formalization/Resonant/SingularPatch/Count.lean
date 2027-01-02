module
public import Resonant.SingularPatch.Index
public import Corner.Separation

@[expose] public noncomputable section
namespace Corner.SingularPatch
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {N k n m j l i o : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G : ℝ → E k → E k}
    {a b c s t r A B C H ε δ η ρ p θ T : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
    {d : Data N} {f g : Field N} {U : Family N} {χ : ClusterChart N k}
open Module Reduce
open PhaseIndex (Sym index nullity)
open RootMotion
variable {M : ℕ} {C₀ : ℝ} {V : ℝ × E k → Field N} {v : Normal}

def region (H p : ℝ) := timeH H '' timeBox H p

def localSet (d : Data N) (A : ℝ) (M : ℕ) (θ H p : ℝ) :=
  {h ∈ region H p | ∃ u, Layer d d.surface A M θ h u ∧ Level d h u 0}

lemma increasing (hh : 0 < H) : StrictMono (timeH H) :=
  fun _ _ h => mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr h) hh

lemma lift_count (hh : 0 < H)
    (hs : ∀ t ∈ timeBox H p, Patch d U χ H A M θ r o t) :
    (exceptional χ.G r (timeBox H p)).encard ≤ (localSet d A M θ H p).encard := by
  apply encard_le_encard_of_injOn (f := timeH H) _ (increasing hh).injective.injOn
  intro t ht
  obtain ⟨ht,hc⟩ := ht
  unfold clean at hc
  push Not at hc
  obtain ⟨x,hx,hn⟩ := hc
  exact ⟨⟨t,ht,rfl⟩,_,(hs t ht).layer x hx,((hs t ht).singular hx hn).2⟩

lemma high (hh : 0 < H) (hv : valid tor k B C)
    (hs : ∀ t ∈ timeBox H p, Patch d U χ H A M θ r o t ∧
      (H^p/2 ≤ |t| → AtEnd d U f χ tor o (timeH H t) t r B C)) :
    ∃ t ∈ timeBox H p, ∃ x, affects χ.G r k t x := by
  have hp : 0 < H^p := Real.rpow_pos_of_pos hh _
  have ha : -(H^p) ∈ timeBox H p := left_mem_Icc.mpr (by linarith)
  have hb : H^p ∈ timeBox H p := right_mem_Icc.mpr (by linarith)
  apply crossing isPreconnected_Icc (fun t ht => (hs t ht).1.slice) ha hb
  · have he := (hs _ ha).2 (by rw [abs_neg,abs_of_pos hp]; linarith)
    simpa [neg_lt_zero.mpr hp] using (hs _ ha).1.center he
  exact ((hs _ hb).1.right ((hs _ hb).2 (by rw [abs_of_pos hp]; linarith)) hv hp).2

theorem one (hh : 0 < H) (hv : valid tor k B C)
    (hw : EndWindow d U f tor k A M θ H p T C₀ B C) :
    1 ≤ (localSet d A M θ H p).encard := by
  obtain ⟨χ,o,hs⟩ := patches hw
  have ht (t : ℝ) (hm : t ∈ timeBox H p) := hs t (abs_le.mpr hm)
  obtain ⟨t,hm,x,hx⟩ := high hh hv ht
  exact one_le_encard_iff_nonempty.mpr ⟨_,⟨t,hm,rfl⟩,_,(ht t hm).1.layer _ hx.1,
    ((ht t hm).1.singular hx.1 hx.2.1).2⟩

theorem two (hh : 0 < H) (hf : SimpleFolds d) (hB : 0 < B) (hc : B+C < 0)
    (hw : EndWindow d U f true 4 A M θ H p T C₀ B C) :
    2 ≤ (localSet d A M θ H p).encard := by
  obtain ⟨χ,o,hs⟩ := patches hw
  have ht (t : ℝ) (hm : t ∈ timeBox H p) := hs t (abs_le.mpr hm)
  apply le_trans _ (lift_count hh (fun t hm => (ht t hm).1))
  have hv : valid true 4 B C := ⟨rfl,hB,hc.ne⟩
  obtain ⟨t,hm,x,hx⟩ := high hh hv ht
  have hp : 0 < H^p := Real.rpow_pos_of_pos hh _
  have ha : -(H^p) ∈ timeBox H p := left_mem_Icc.mpr (by linarith)
  have hb : H^p ∈ timeBox H p := right_mem_Icc.mpr (by linarith)
  have hl := (ht _ ha).1.no_zero ((ht _ ha).2 (by rw [abs_neg,abs_of_pos hp]; linarith))
    hB hc (neg_lt_zero.mpr hp) (by decide)
  have hr := ((ht _ hb).1.right ((ht _ hb).2 (by rw [abs_of_pos hp]; linarith)) hv hp).1
  obtain ⟨s,hn,y,hy⟩ := crossing isPreconnected_Icc (fun t h => (ht t h).1.slice) hb ha hr hl
  have hne : t ≠ s := by
    rintro rfl
    exact (by decide : ¬ 4 ≤ 0 + 1) ((ht t hm).1.overlap hf hx hy)
  rw [← encard_pair hne]
  apply encard_le_encard
  exact insert_subset ⟨hm,fun h => hx.2.1 (h _ hx.1)⟩
    (singleton_subset_iff.mpr ⟨hn,fun h => hy.2.1 (h _ hy.1)⟩)

end Corner.SingularPatch
