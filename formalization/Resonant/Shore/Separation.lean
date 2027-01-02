module
public import Resonant.Shore.Bounds

@[expose] public noncomputable section
namespace Corner.Shore
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Flatten RefBuild Mobile Coast
variable {N : ℕ} {d e : Data N} {x y z a n : E N} {u w f g p q : Field N}
  {i j k : ℕ} {ρ r s t C K ε : ℝ} {S : Set (Data N)}
  {Φ Ψ : E N → E N} {B : ℕ → Data N} {P Q : ℕ → E N → E N} {X Y : ℕ → E N}


open Outside

lemma margin (hs : SmoothCompactData S) :
    ∃ ε > 0, ∀ d ∈ S, ∀ x ∈ frontier d.Ω, d.r₀ + ε ≤ infDist x d.surface := by
  by_contra! hn
  choose B hb X hx hu using fun i : ℕ => hn ((i:ℝ)+1)⁻¹ (by positivity)
  have hg (i) := hs.1 _ (hb i)
  choose Y hy he' using fun i => (hg i).2.2.2.2.2.1.isClosed.exists_infDist_eq_dist
    (hg i).2.2.2.2.1 (X i)
  obtain ⟨σ,hσ,d,hd,P,Q,M,W,x,_,hw,ht,he⟩ := Mobile.select hs hb (X := X)
    (fun i => frontier_subset_closure (hx i))
  have hw' (i) : W i ∈ frontier d.Ω := by
    have h : P i (W i) ∈ frontier ((B ∘ σ) i).Ω := by rw [he]; exact hx _
    have h' := edge_map (M.coord i).symm (M.valid i) M.limit h
    rwa [((M.coord i).forward _ (hw i)).2.2] at h'
  have hm := isClosed_frontier.mem_of_tendsto ht (Eventually.of_forall hw')
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hl : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have H : Roam.Flow U (B ∘ σ) d :=
    ⟨⟨S,hs,.of_forall fun _ => hb _⟩,P,Q,M.reindex (tendsto_id.mono_left hl)⟩
  obtain ⟨y,hy',ht'⟩ := H.surface (a := Y ∘ σ) (.of_forall fun _ => hy _)
  have hx' : Tendsto (X ∘ σ) U (𝓝 x) :=
    ((M.direct (.of_forall hw) ht 0).value.congr' (.of_forall he)).mono_left hl
  have h₀ : Tendsto (fun i : ℕ => ((i:ℝ)+1)⁻¹) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have hu' : dist x y ≤ d.r₀ + 0 :=
    le_of_tendsto_of_tendsto (hx'.dist ht') (H.radius.add (h₀.comp (hσ.tendsto_atTop.mono_left hl)))
      (Eventually.of_forall fun i => (he' (σ i)).symm.trans_le (hu _).le)
  rw [add_zero] at hu'
  obtain ⟨T⟩ := collar M.limit
  rw [M.limit.isOpen.frontier_eq] at hm
  exact hm.2 (T.local_info _ ((infDist_le_dist_of_mem hy').trans_lt (hu'.trans_lt T.radius))).1

lemma separation (hs : SmoothCompactData S) :
    ∃ ε > 0, ∀ d ∈ S, ∀ x, d.r₀ + ε ≤ surfDist d x + bdryDist d x := by
  obtain ⟨ε,hε,h⟩ := margin hs
  refine ⟨ε,hε,fun d hd x => ?_⟩
  obtain ⟨hy,he⟩ := foot_info (hs.1 _ hd) x
  rw [he,dist_comm]
  exact (h d hd _ hy).trans infDist_le_infDist_add_dist

lemma boundary {a b : ℝ} (hw : Wall d a) (hd : Geometry d) 
    (hb : 0 < b) (ha : b ≤ a) (hg : ∀ x, d.r₀ + b ≤ surfDist d x + bdryDist d x) : BoundaryCollar d b := by
  refine ⟨hb,fun y hy n hn s hs => ?_⟩
  have ht : |s| < a := (abs_of_nonneg hs.1).trans_lt (hs.2.trans_le ha)
  obtain ⟨hdist,hu⟩ := hw.unique hd hy ht
  rw [abs_of_nonneg hs.1] at hdist hu
  have he : y - s • n = ray d y s := by rw [ray,inward_eq hd hy hn,smul_neg,sub_eq_add_neg]
  rw [he]
  refine ⟨?_,?_,hdist,hu⟩
  · rcases hs.1.eq_or_lt with h|h
    · rw [← h,ray,zero_smul,add_zero]
      exact frontier_subset_closure hy
    exact subset_closure ((hw.local_data _ hy s ht).2.1.mpr h)
  intro h
  have hh := hg (ray d y s)
  unfold surfDist at hh
  linarith [strip_dist hd h,hs.2]

end Corner.Shore
