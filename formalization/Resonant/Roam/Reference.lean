module
public import Resonant.Roam.Chart

@[expose] public noncomputable section
namespace Corner.Roam
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped ContDiff RealInnerProductSpace NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Outside Zoom
variable {N n j k : ℕ} {d : Data N} {S : Set (Data N)} {D : Set (E N)}
  {x y e : E N} {f g u p : Field N} {s r₀ t ε : ℝ}
  {ι : Type} {l : Filter ι} {U : Ultrafilter ι} {A F : ι → Field N} {P : ι → Data N}
  {Φ Ψ : ι → E N → E N} {L : ι → Set (E N)}
  {Λ : ι → Set (E N)} {b a : ι → E N} {r h c : ι → ℝ} {B θ κ C ρ : ℝ} {M : ℕ} {v : Normal}
  {R : Refs N} {Y : Directions N}

variable (J : Sheet v S R)
include J
lemma Sheet.reference_at (V : View l P d a h y)
    (hP : Picks l S P Λ) (hD : Label d D) (ha : ∀ᶠ i in l, a i ∈ Λ i ↔ y ∈ D) (ht : Tendsto r l (𝓝 s)) :
    Tendsto (fun i => ((seqR R P Λ h i-(P i).p) ((P i).atR (a i) (h i*r i)))/h i) l (𝓝 (W₀ v d D y s)) := by
  obtain ⟨C,_,hC⟩ := J.book.uniform 0 0 0 0
  have hw := V.leading J.book.normal hD (hP.mono fun _ hi => hi.2) ha ht
  have hk : Tendsto (fun i => C*h i*(1+(r i)^2)) l (𝓝 0) := by
    simpa using (V.zero.const_mul C).mul ((ht.pow 2).const_add 1)
  let g := fun i => ((seqR R P Λ h i-(P i).p) ((P i).atR (a i) (h i*r i)))/h i
  have he : Tendsto (fun i => 2*(g i-W₀ v (P i) (Λ i) (a i) (r i))) l (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hk
    filter_upwards [V.center,hP,V.small.eventually hC,short_scaled V.small ht] with i hi hpi ha hh
    have hb' := (ha _ hpi.1 _ hpi.2 _ hi _ hh).2.1
    have h0 := (J.book.expansion hpi.1 hpi.2).1 _ hi (r i)
    rw [sub_zero,Real.norm_eq_abs]
    have heq : 2*(g i-W₀ v (P i) (Λ i) (a i) (r i)) = jetError (P i) (R (P i) (Λ i)) (J.book.jets (P i) (Λ i)) 0 (h i) (a i) (r i) := by
      simp [jetError,Z,g,seqR,h0]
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

lemma Sheet.reference_trace (V : View U P d a h y)
    (hP : Picks U S P Λ) (hD : Label d D) (ha : ∀ᶠ i in U, a i ∈ Λ i ↔ y ∈ D) (hJ : BoundedJets U (field a h P (seqR R P Λ h))) (s : ℝ) :
    trace (d.normal y) (limF U (field a h P (seqR R P Λ h))) s = W₀ v d D y s := by
  have ht := J.reference_at V hP hD ha (tendsto_const_nhds (x := s))
  refine tendsto_nhds_unique (hJ.tend tendsto_id ((V.normal).const_smul s))
    (ht.congr' (Eventually.of_forall fun i => ?_))
  simp [field,sample,zoom,Data.atR,mul_smul,div_eq_inv_mul]

end Corner.Roam
