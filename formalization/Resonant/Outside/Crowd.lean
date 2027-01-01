module
public import Resonant.Outside.Along

/-! Arbitrarily many separated points at which the displacement
is small, if the layer inequalities hold and a negative mode exists. -/
public noncomputable section
namespace Corner.Outside
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical
open scoped ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
variable {N : ℕ} {d : Data N} {hd : Geometry d} {h : ℝ} {u v : Field N}
variable {z w : Space hd} {F : Field N}
set_option maxHeartbeats 900000
open Nonlinear
variable {c C : ℝ} {U : Field N}
variable {x y : E N} {K R : ℝ}
variable {D B θ r : ℝ} {M : ℕ}
variable {f : Field N} {e a : E N} {k : ℕ}
variable {δ L : ℝ} {T : Collar d}

lemma Collar.uniform (T : Collar d) (hd : Geometry d) (hδ : 0 < δ) (B L : ℝ) :
    ∀ᶠ h in 𝓝 (0:ℝ), ∀ x ∈ d.closed, 0 < h → |d.q x| ≤ B*h →
      ∃ e, T.Segment e δ L h x := by
  apply hd.compact.eventually_forall_of_forall_eventually
  intro y hy
  by_cases hq : d.q y = 0
  · filter_upwards [T.full_segment hd (y := y) ⟨hy,hq⟩ hδ L] with z hz
    exact fun h _ => hz h
  have hc : ContinuousAt (fun z : ℝ × E N => |d.q z.2|) (0,y) :=
    ((hd.gap_smooth y hy).continuousAt.comp_of_eq continuousAt_snd rfl).abs
  have ha : ContinuousAt (fun z : ℝ × E N => B*z.1) (0,y) :=
    continuousAt_const.mul continuousAt_fst
  filter_upwards [ha.eventually_lt hc (by simpa using abs_pos.mpr hq)] with z hz
  exact fun _ he => (hz.not_ge he).elim

lemma Collar.Segment.many (S : T.Segment e δ (4*(k:ℝ)) h x) (hd : Geometry d)
    (hm : Member d B M θ h u) (hn : u x < d.p x)
    (hδ : 0 < δ) (hs : B*h^(1-θ)*2 ≤ δ) (hc : 2*δ*(4*(k:ℝ)) ≤ c/2) :
    Many d h c u k := by
  have hh := hm.1.1
  refine ⟨fun i => T.curve x e (4*(i.val:ℝ)*h),
    fun i => (S.control _ (sample_times hh i)).interior,?_,?_⟩
  · intro i
    have ht := sample_times hh i
    apply (S.displacement hd hm hn ht).trans
    calc
      _ ≤ 2*δ * (4*(k:ℝ)*h) := mul_le_mul (by linarith) ht.2 ht.1 (by positivity)
      _ ≤ c/2*h := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hc hh.le
  · intro i j hij
    exact (sample_dist hh i j hij).trans (S.separated (sample_times hh j) (sample_times hh i))

lemma crowd (hd : Geometry d) (hc : 0 < c) (k : ℕ) (B : ℝ) (ho : Orders M θ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ u : Field N, Member d B M θ h u →
      (∃ x ∈ d.Ω, u x < d.p x) → Many d h c u k := by
  obtain ⟨T⟩ := collar hd
  let δ : ℝ := c / (16*((k:ℝ)+1))
  have hp : 0 < δ := by unfold δ; positivity
  have hδ : 2*δ*(4*(k:ℝ)) ≤ c/2 := by
    unfold δ
    field_simp
    linarith
  have hθ := sub_pos.mpr ho.2.2
  have ht : ContinuousAt (fun h : ℝ => B*h^(1-θ)*2) 0 :=
    (continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inr hθ.le))).mul
      continuousAt_const
  have hs : B*(0:ℝ)^(1-θ)*2 < δ := by simp [Real.zero_rpow hθ.ne',hp]
  filter_upwards [(T.uniform hd hp B (4*(k:ℝ))).filter_mono nhdsWithin_le_nhds,
    (ht.eventually (gt_mem_nhds hs)).filter_mono nhdsWithin_le_nhds] with h hT hsmall
  intro u hm hn
  obtain ⟨x,hx,hneg⟩ := hn
  obtain ⟨e,S⟩ := hT x (subset_closure hx) hm.1.1 (locate hm (subset_closure hx) hneg)
  exact S.many hd hm hneg hp (le_of_lt hsmall) hδ

end Corner.Outside
