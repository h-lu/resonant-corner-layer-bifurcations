module
public import Resonant.Reflecting.Boundary

@[expose] public noncomputable section
namespace Corner.Reflecting
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Flatten
variable {N : ℕ} {d e : Data N} {x y z a n : E N} {u w f g p q : Field N}
  {i j k : ℕ} {ρ r s t C K ε : ℝ}

lemma classical_scale (hf : ClassicalField d f) (s : ℝ) :
    ClassicalField d (fun x => s*f x) := by
  refine ⟨fun _ hx => contDiffAt_const.mul (hf.1 _ hx),?_⟩
  intro x hx n hn
  have hd := ((hf.1 _ (frontier_subset_closure hx)).differentiableAt (by simp)).hasFDerivAt
  rw [(hd.const_mul s).fderiv]
  simp [hf.2 _ hx n hn]

lemma score_continuous (H : Weight d p C) (hf : ClassicalField d f) (hg : ClassicalField d g)
    (ρ : ℝ) : ContinuousOn (score f g p ρ) (d.closed ×ˢ d.closed) := by
  have hc : ContinuousOn (fun v : E N × E N => arc ρ (dist v.1 v.2)) (d.closed ×ˢ d.closed) :=
    (show Continuous _ by unfold arc; fun_prop).continuousOn
  have hp : ContinuousOn p d.closed :=
    fun _ hx => (H.point _ hx).smooth.continuousAt.continuousWithinAt
  have h₁ : ContinuousOn f d.closed :=
    fun _ hx => (hf.1 _ hx).continuousAt.continuousWithinAt
  have h₂ : ContinuousOn g d.closed :=
    fun _ hx => (hg.1 _ hx).continuousAt.continuousWithinAt
  exact ((h₁.comp continuousOn_fst (mapsTo_fst_prod ..)).sub (hc.mul
    (hp.comp continuousOn_fst (mapsTo_fst_prod ..)))).add
    ((h₂.comp continuousOn_snd (mapsTo_snd_prod ..)).sub (hc.mul
      (hp.comp continuousOn_snd (mapsTo_snd_prod ..))))

def pairs (d : Data N) (ρ : ℝ) := (d.closed ×ˢ d.closed) ∩
  {v : E N × E N | dist v.1 v.2 ≤ ρ}

lemma maximum (H : Weight d p C) (hf : ClassicalField d f) (hg : ClassicalField d g)
    (hρ : ρ ≤ 1) (ht : C*ρ ≤ 1/10)
    (hb : ∀ x ∈ d.closed, f x + g x ≤ 0)
    (hF : ∀ x ∈ d.closed, f x ≤ ρ^2 ∧ -1 ≤ Lap f x)
    (hG : ∀ x ∈ d.closed, g x ≤ ρ^2 ∧ -1 ≤ Lap g x)
    (hx : x ∈ d.closed) (hy : y ∈ d.closed) (hs : dist x y ≤ ρ) :
    score f g p ρ (x,y) ≤ 0 := by
  have hm : (x,y) ∈ pairs d ρ := ⟨⟨hx,hy⟩,hs⟩
  have hk : IsCompact (pairs d ρ) := (H.domain.compact.prod H.domain.compact).inter_right
    (isClosed_le (continuous_fst.dist continuous_snd) continuous_const)
  obtain ⟨⟨z,w⟩,⟨⟨hz,hw⟩,he⟩,h⟩ := hk.exists_isMaxOn ⟨_,hm⟩
    ((score_continuous H hf hg ρ).mono inter_subset_left)
  apply (h hm).trans
  by_contra! hp
  change 0 < score f g p ρ (z,w) at hp
  have hne : z ≠ w := by
    rintro rfl
    simp [score,arc] at hp
    exact hp.not_ge (hb _ hz)
  have hr : dist z w < ρ := by
    refine (show dist z w ≤ ρ from he).lt_of_ne fun hh => ?_
    simp only [score,hh,arc] at hp
    linarith [(hF z hz).1,(hG w hw).1,
      mul_le_mul_of_nonneg_left (H.point z hz).lower (sq_nonneg ρ),
      mul_le_mul_of_nonneg_left (H.point w hw).lower (sq_nonneg ρ),sq_nonneg ρ]
  have hz' : z ∈ d.Ω := by
    by_contra hn
    have h₀ : z ∈ frontier d.Ω := H.domain.isOpen.frontier_eq.symm ▸ ⟨hz,hn⟩
    obtain ⟨v,hv,he',hl⟩ := boundary H h₀ hw hne hr hf g
    exact hl.not_ge (h (show (v,w) ∈ pairs d ρ from ⟨⟨subset_closure hv,hw⟩,he'.le⟩))
  have hw' : w ∈ d.Ω := by
    by_contra hn
    have h₀ : w ∈ frontier d.Ω := H.domain.isOpen.frontier_eq.symm ▸ ⟨hw,hn⟩
    obtain ⟨v,hv,he',hl⟩ := boundary H h₀ hz hne.symm (by rwa [dist_comm]) hg f
    rw [score_swap,score_swap g f p ρ v] at hl
    rw [dist_comm] at he'
    exact hl.not_ge (h (show (z,v) ∈ pairs d ρ from ⟨⟨hz,subset_closure hv⟩,he'.le⟩))
  refine interior hne hr.le hρ ht (H.point z hz) (H.point w hw) (hf.1 z hz)
    (hg.1 w hw) (hF z hz).2 (hG w hw).2 (h.isLocalMax ?_)
  exact inter_mem (prod_mem_nhds (mem_of_superset (H.domain.isOpen.mem_nhds hz') subset_closure)
    (mem_of_superset (H.domain.isOpen.mem_nhds hw') subset_closure))
    ((continuous_fst.dist continuous_snd).continuousAt.preimage_mem_nhds (Iic_mem_nhds hr))

end Corner.Reflecting
