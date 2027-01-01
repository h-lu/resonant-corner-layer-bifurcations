module
public import Resonant.MeanZoom.Residual

@[expose] public noncomputable section
namespace Corner.MeanZoom
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped ContDiff RealInnerProductSpace NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Outside Zoom
variable {N n j k : ℕ} {d : Data N} {S : Set (Field N)} {D : Set (E N)}
  {x y e : E N} {f g u p : Field N} {s r₀ t ε : ℝ}
  {ι : Type} {l : Filter ι} {U : Ultrafilter ι} {A P Q : ι → Field N}
  {b a : ι → E N} {r h c : ι → ℝ} {B θ κ C ρ : ℝ} {M : ℕ} {v : Normal}
  {R : Refs N} {W : Jets N} {Y : Directions N}

variable (J : Sheet v d S D R)
include J
lemma Sheet.reference_at [l.NeBot] (V : View l d a h y)
    (hP : ∀ᶠ i in l, P i ∈ S) (ht : Tendsto r l (𝓝 s)) :
    Tendsto (fun i => ((seqR d D R P h i-P i) (d.atR (a i) (h i*r i)))/h i) l (𝓝 (W₀ v d D y s)) := by
  obtain ⟨_,W,_,_,_,hb⟩ := J.bounds
  obtain ⟨C,hc,hC⟩ := hb.2.2.2.2.2.1 0 0 0 0
  obtain ⟨i,hi⟩ := hP.exists
  have hW := (hb.1.2.1 _ ⟨P i,hi,rfl⟩ D J.label).2.1
  have hw : Tendsto (fun i => W₀ v d D (a i) (r i)) l (𝓝 (W₀ v d D y s)) := by
    have he := (hW.2.1 0 y V.base s).continuousAt.tendsto.comp (V.tend.prodMk_nhds ht)
    change Tendsto (fun k => W (d.mean (P i)) D 0 (a k) (r k)) l
      (𝓝 (W (d.mean (P i)) D 0 y s)) at he
    rw [hW.1 y V.base s] at he
    refine he.congr' ?_
    filter_upwards [V.center] with k hk using hW.1 _ hk _
  have hk : Tendsto (fun i => C*h i*(1+(r i)^2)) l (𝓝 0) := by
    simpa using (V.zero.const_mul C).mul ((ht.pow 2).const_add 1)
  let g := fun i => ((seqR d D R P h i-P i) (d.atR (a i) (h i*r i)))/h i
  have he : Tendsto (fun i => 2*(g i-W₀ v d D (a i) (r i))) l (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hk
    filter_upwards [V.center,hP,V.small.eventually hC,short_scaled V.small ht] with i hi hpi ha hh
    have hb' := (ha _ ⟨P i,hpi,rfl⟩ D J.label _ hi _ hh).2.1
    have h0 := (hb.1.2.1 _ ⟨P i,hpi,rfl⟩ D J.label).2.1.1 _ hi (r i)
    rw [sub_zero,Real.norm_eq_abs]
    have heq : 2*(g i-W₀ v d D (a i) (r i)) = jetError (d.mean (P i)) (baseR d D R (P i)) (W (d.mean (P i)) D) 0 (h i) (a i) (r i) := by
      change W (d.mean (P i)) D 0 (a i) (r i) = W₀ v d D (a i) (r i) at h0
      simp [jetError,Z,g,seqR,h0,show (d.mean (P i)).atR = d.atR from rfl,
        show (d.mean (P i)).p = P i from rfl]
      ring
    rw [heq]
    simpa only [covNorm,cov,iteratedDeriv_zero,logD,Real.exp_zero,mul_one,Finset.univ_unique,
      Finset.sum_singleton,Real.sqrt_sq_eq_abs,Nat.zero_add,pow_one,Real.sq_sqrt (by positivity :
        (0:ℝ) ≤ 1+(r i)^2)] using! hb'
  have hh := (he.div_const 2).add hw
  exact (show Tendsto g l (𝓝 (W₀ v d D y s)) by
    rw [zero_div,zero_add] at hh
    apply hh.congr'
    exact Eventually.of_forall fun i => by ring)

lemma Sheet.reference_trace (V : View U d a h y)
    (hP : ∀ᶠ i in U, P i ∈ S) (hJ : BoundedJets U (field a h P (seqR d D R P h))) (s : ℝ) :
    trace (d.normal y) (limF U (field a h P (seqR d D R P h))) s = W₀ v d D y s := by
  have ht := J.reference_at V hP (tendsto_const_nhds (x := s))
  refine tendsto_nhds_unique (hJ.tend tendsto_id ((V.normal J.base).const_smul s))
    (ht.congr' (Eventually.of_forall fun i => ?_))
  simp [field,sample,zoom,Data.atR,mul_smul,div_eq_inv_mul]



end Corner.MeanZoom
