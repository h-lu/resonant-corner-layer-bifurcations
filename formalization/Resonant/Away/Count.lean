module
public import Resonant.Away.Branch
public import Resonant.Away.Upper
public import Resonant.Away.Labels
public import Resonant.Reduce.Assemble

@[expose] public noncomputable section
namespace Corner.Away
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}

open Physical Nonlinear Folds Reduce
variable {U : Family N} {D' : Set (E N)} {a L' : ℝ} {V₀ : Normal}
variable {M : ℕ} {θ : ℝ} {P' : Set (E N) → Family N}


lemma unique_on_gap (hg : Gap d h (U h) (h^L')) (hr : ReductionAt d D' U C M θ L' h)
    {u w : Field N} (hu : Layer d D' C M θ h u) (hw : Layer d D' C M θ h w) :
    Same d u w := by
  obtain ⟨k,_,_,hf,_,Y,G,_,_,he⟩ := hr
  have h0 : k = 0 := by
    by_contra hn
    obtain ⟨b,hb,hm⟩ := hf.2.1 ⟨0,Nat.pos_of_ne_zero hn⟩
    exact (hg b ⟨_,hm⟩).not_ge (abs_le.mpr hb)
  subst k
  obtain ⟨x,⟨_,hx⟩,_⟩ := he u hu
  obtain ⟨y,⟨_,hy⟩,_⟩ := he w hw
  rw [Subsingleton.elim y x] at hy
  exact EqOn.trans hx (EqOn.symm hy)

lemma gap_count (hd : Geometry d) (hv : Calibrated V₀) (hD : Label d D')
    (hr : Reference V₀ d D' U) (ho : Orders M θ) (hL : 0 < L') (hm : L' < m₀ M θ) :
    ∀ᶠ C in atTop, ∀ᶠ h in 𝓝[>] (0:ℝ),
      Gap d h (U h) (h^L') → OnePerLabel d C M θ h D' := by
  obtain ⟨Y,_,hy,hf⟩ := gap_branch hd hv hD hr hL
  filter_upwards [Zoom.converse_single hd hv hD hr ho] with C hC
  filter_upwards [hC,hy,hf (1+m₀ M θ),Zoom.smoothN hr.1,class_small hd hv hD hr ho C hm,
    nearby_sign hd hv hD hr hL,eventually_mem_nhdsWithin] with h hc he hf hs hm hp hh hg
  have hy := hc (Y h) (he hg).1.2.1 (hf hg)
  exact ⟨_,hy,fun w hw => unique_on_gap hg (reduction ⟨d,hd⟩ hD hh hs.1 hs.2 hm hp) hy hw⟩

lemma all_gaps (hd : Geometry d) (hv : Calibrated V₀)
    (hr : References V₀ d P') (hL : 0 < L') :
    ∀ᶠ h in 𝓝[>] (0:ℝ), Nonresonant d P' L' h →
      ∀ D, Label d D → Gap d h (P' D h) (h^L') := by
  have h₀ : Label d ∅ := ⟨empty_subset _,by simp⟩
  filter_upwards [upper_gap hd hv (hr ∅ h₀) hL] with h hi hg D hD
  rcases D.eq_empty_or_nonempty with rfl|hn
  · exact hi
  exact hg D hD hn

lemma all_labels (hd : Geometry d) (hv : Calibrated V₀)
    (hr : References V₀ d P') (ho : Orders M θ) (hL : 0 < L') (hm : L' < m₀ M θ) :
    ∀ᶠ C in atTop, ∀ᶠ h in 𝓝[>] (0:ℝ), Nonresonant d P' L' h → AllLabels d C M θ h := by
  let : Finite (Labels d) := (Zoom.labels_finite hd).to_subtype
  have he := eventually_all.mpr fun D : Labels d => gap_count hd hv D.2 (hr D D.2) ho hL hm
  filter_upwards [he] with C hc
  filter_upwards [eventually_all.mpr hc,Zoom.recover_label hd C ho,all_gaps hd hv hr hL]
    with h hh hy ha hg
  exact count_layers hd (fun D hD => hh ⟨D,hD⟩ (ha hg D hD)) hy

end Corner.Away
