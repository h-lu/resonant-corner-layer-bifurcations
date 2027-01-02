module
public import Resonant.Folds.Bounded

@[expose] public noncomputable section
namespace Corner.Folds
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical Nonlinear
open scoped ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {N : ℕ}
variable {B : Base N} {x y : E N} {f g : Field N} {u v w : X B} {h a : ℝ}
variable {φ : Field N} {μ : ℝ} {z : X B}
variable {K U : Set (E N)}
variable {p p' : Y B} {r : X B} {b : ℝ}
variable {R : ℝ} {Z : ℕ → X B} {P : ℕ → Y B} {Q : ℕ → YY B}


lemma limit_box (hR : 0 < R) (hz : Tendsto Z atTop (𝓝 z)) (hp : Tendsto P atTop (𝓝 p))
    (hP : ∀ i, P i ∈ box R (Z i)) : p ∈ box R z := by
  have ha : p.1 ∈ Icc R⁻¹ R := isClosed_Icc.mem_of_tendsto hp.fst_nhds
    (Eventually.of_forall fun i => (hP i).2.1)
  refine ⟨⟨(inv_pos.mpr hR).trans_le ha.1,?_⟩,ha,
    le_of_tendsto hp.snd_nhds.fst_nhds.norm (Eventually.of_forall fun i => (hP i).2.2)⟩
  have h := (aug_smooth B).continuous.continuousAt.tendsto.comp (hp.prodMk_nhds hz)
  exact tendsto_nhds_unique h (tendsto_const_nhds.congr fun i => (hP i).1.2.symm)

lemma extract_box (hR : 0 < R) (hz : Tendsto Z atTop (𝓝 z)) (hP : ∀ i, P i ∈ box R (Z i)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ p ∈ box R z, Tendsto (P ∘ s) atTop (𝓝 p) := by
  obtain ⟨M,hM⟩ := hz.norm.bddAbove_range
  obtain ⟨T,hT,hs⟩ := compact_packed B R M
  obtain ⟨x,_,s,hs',hx⟩ := hT.tendsto_subseq (x := packed ∘ P)
    (fun i => hs _ (hM (mem_range_self i)) _ (hP i))
  have hax : x.1 ∈ Icc R⁻¹ R := isClosed_Icc.mem_of_tendsto hx.fst_nhds
    (Eventually.of_forall fun i => (hP (s i)).2.1)
  have ha := (inv_pos.mpr hR).trans_le hax.1
  have hn : ‖x.1⁻¹ • x.2.2‖ = 1 := by
    have h := ((hx.fst_nhds.inv₀ ha.ne').smul hx.snd_nhds.snd_nhds).norm
    exact tendsto_nhds_unique h (tendsto_const_nhds.congr fun i => (packed_one (hP (s i)).1).symm)
  have ht : Tendsto (P ∘ s) atTop (𝓝 (unpack x)) :=
    ((unpack_cont ha hn).tendsto.comp hx).congr fun i => unpack_packed (hP (s i)).1
  exact ⟨s,hs',unpack x,limit_box hR (hz.comp hs'.tendsto_atTop) ht (fun _ => hP _),ht⟩

lemma compact_box (hR : 0 < R) (z : X B) : IsCompact (box R z) := by
  refine isCompact_iff_isSeqCompact.mpr (fun P hP => ?_)
  obtain ⟨s,hs,p,hp,ht⟩ := extract_box hR (tendsto_const_nhds (x := z)) hP
  exact ⟨p,hp,s,hs,ht⟩

def twins (R : ℝ) (z : X B) := {x : YY B | x.1 ∈ box R z ∧ x.2 ∈ box R z ∧
  x.1.1 = x.2.1 ∧ R⁻¹ ≤ ‖x.1.2.1 - x.2.2.1‖}

lemma twins_ne (hR : 0 < R) (ht : (p,p') ∈ twins R z) : p.2.1 ≠ p'.2.1 := by
  intro h
  have hh := ht.2.2.2
  change R⁻¹ ≤ ‖p.2.1-p'.2.1‖ at hh
  rw [h,sub_self,norm_zero] at hh
  exact (inv_pos.mpr hR).not_ge hh

lemma extract_twins (hR : 0 < R) (hz : Tendsto Z atTop (𝓝 z)) (hQ : ∀ i, Q i ∈ twins R (Z i)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ x ∈ twins R z, Tendsto (Q ∘ s) atTop (𝓝 x) := by
  obtain ⟨s,hs,p,hp,ht⟩ := extract_box hR hz (P := fun i => (Q i).1) (fun i => (hQ i).1)
  obtain ⟨t,ht',p',hp',ht''⟩ := extract_box hR (hz.comp hs.tendsto_atTop)
    (P := fun i => (Q (s i)).2) (fun i => (hQ (s i)).2.1)
  have hw := ht.comp ht'.tendsto_atTop
  refine ⟨s ∘ t,hs.comp ht',(p,p'),⟨hp,hp',?_,?_⟩,hw.prodMk_nhds ht''⟩
  · exact tendsto_nhds_unique hw.fst_nhds (ht''.fst_nhds.congr fun i => (hQ (s (t i))).2.2.1.symm)
  · exact ge_of_tendsto (hw.snd_nhds.fst_nhds.sub ht''.snd_nhds.fst_nhds).norm
      (Eventually.of_forall fun i => (hQ (s (t i))).2.2.2)


end Corner.Folds

