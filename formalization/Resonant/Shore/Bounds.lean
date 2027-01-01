module
public import Resonant.Shore.Lift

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


lemma bounds (hs : SmoothCompactData S) (hw : ∀ d ∈ S, Wall d r)
    (hc : C < r) (k : ℕ) :
    ∃ K > 0, ∀ d ∈ S, ∀ x, bdryDist d x ≤ C →
      ‖iteratedFDeriv ℝ k (coords d) x‖ ≤ K := by
  by_contra! hn
  choose B hb Y hy hu using fun i : ℕ => hn (i+1) (by positivity)
  have hB (i) := hs.1 _ (hb i)
  let Z i := foot (B i) (Y i)
  have hz (i) : Z i ∈ frontier (B i).Ω := (foot_info (hB i) _).1
  obtain ⟨σ,hσ,d,hd,P,Q,M,X,x,_,hx,ht,he⟩ := Mobile.select hs hb
    (X := Z) (fun i => frontier_subset_closure (hz i))
  have hx' (i) : X i ∈ frontier d.Ω := by
    have h : P i (X i) ∈ frontier ((B ∘ σ) i).Ω := by rw [he]; exact hz _
    have h' := edge_map (M.coord i).symm (M.valid i) M.limit h
    rwa [((M.coord i).forward _ (hx i)).2.2] at h'
  have hm := isClosed_frontier.mem_of_tendsto ht (Eventually.of_forall hx')
  have hv (i) : |depth (B i) (Y i)| ≤ C := (foot_ray (hB i) _).2.trans_le (hy i)
  obtain ⟨s,hs',τ,hτ,hs''⟩ := (isCompact_Icc (a := -C) (b := C)).tendsto_subseq
    (x := fun i => depth (B (σ i)) (Y (σ i))) (fun _ => abs_le.mp (hv _))
  have h := coords_tracks (Y := Y ∘ σ ∘ τ) (M.reindex hτ.tendsto_atTop)
    (fun _ => hx' _) hm (ht.comp hτ.tendsto_atTop)
    (fun _ => hw _ (hb _)) (hw _ hd) (fun _ => (hv _).trans_lt hc)
    (fun _ => he _) hs'' ((abs_le.mpr hs').trans_lt hc) k
  have ha := (h.atOrder k le_rfl).norm
  have ht' := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (hσ.comp hτ).tendsto_atTop
  let A := ‖iteratedFDeriv ℝ k (coords d) (ray d x s)‖
  obtain ⟨i,hi,hg⟩ := ((ha.eventually (Iio_mem_nhds (lt_add_one A))).and
    (ht'.eventually (eventually_ge_atTop A))).exists
  exact (hu (σ (τ i))).not_ge (le_trans (le_of_lt hi) (add_le_add_left hg 1))

lemma depth_bounds (hs : SmoothCompactData S) (hw : ∀ d ∈ S, Wall d r)
    (hc : C < r) (k : ℕ) :
    ∃ K > 0, ∀ d ∈ S, ∀ x, bdryDist d x ≤ C →
      ‖iteratedFDeriv ℝ k (depth d) x‖ ≤ K := by
  obtain ⟨K,hK,h⟩ := bounds hs hw hc k
  let L := ContinuousLinearMap.snd ℝ (E N) ℝ
  refine ⟨‖L‖*K+1,by positivity,fun d hd x hx => ?_⟩
  have hf := ((hw d hd).regular (hs.1 d hd) (hx.trans_lt hc)).1
  change ‖iteratedFDeriv ℝ k (L ∘ coords d) x‖ ≤ _
  rw [L.iteratedFDeriv_comp_left hf (by simp)]
  exact (L.norm_compContinuousMultilinearMap_le _).trans
    ((mul_le_mul_of_nonneg_left (h _ hd _ hx) (norm_nonneg _)).trans (le_add_of_nonneg_right zero_le_one))

end Corner.Shore
