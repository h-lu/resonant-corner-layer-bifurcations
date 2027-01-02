module
public import Resonant.Zoom.Reference

@[expose] public noncomputable section
namespace Corner.Zoom
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical Up
open scoped Classical ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e a : E N} {r s : ℝ} {f g u : Field N} {F Φ : E N → E N}
variable {ι : Type} {l : Filter ι} {A P Q : ι → Field N}

open Outside
variable {U : Ultrafilter ι} {b a : ι → E N} {r h c : ι → ℝ}

variable {B θ : ℝ} {M : ℕ}

variable {v : Normal} {κ C ρ : ℝ} {W : Line} {D' : Set (E N)} {R : Family N}



lemma absorb (C K : ℝ) : ∀ᶠ t in 𝓝[>] (0:ℝ), C*t^(|K|+1) ≤ t^K := by
  have hz : Tendsto (fun t : ℝ => C*t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from tendsto_id.mono_right nhdsWithin_le_nhds).const_mul C
  filter_upwards [eventually_mem_nhdsWithin,hz.eventually (Iio_mem_nhds zero_lt_one),
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds zero_lt_one : Iio (1:ℝ) ∈ 𝓝 0)]
    with t ht he ht'
  have hp : 0 < t := ht
  rw [Real.rpow_add_one hp.ne',mul_left_comm]
  exact (mul_le_of_le_one_right (by positivity) (le_of_lt he)).trans
    (Real.rpow_le_rpow_of_exponent_ge hp (le_of_lt ht') (le_abs_self K))

lemma residual_flat (hr : ResidualFlat d R) : FlatOn d univ (residual d R) 0 := by
  simpa [logD] using hr 0

lemma residual_bound (hr : ResidualFlat d R) (j : ℕ) (K : ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ d.closed, ‖iteratedFDeriv ℝ j (residual d R t) x‖ ≤ t^K := by
  obtain ⟨C,_,hC⟩ := (residual_flat hr).2 j (|K|+1) (by positivity)
  filter_upwards [hC,absorb C K] with t ht he x hx
  exact le_trans (by simpa using ht trivial x hx) he

lemma residual_value (hr : ResidualFlat d R) (K : ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), SupLE d (residual d R t) (t^K) := by
  filter_upwards [residual_bound hr 0 K] with t ht x hx
  simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using ht x hx

def SmallJets (l : Filter ι) (d : Data N) (c : ι → ℝ) (A : ι → Field N) :=
  (∀ᶠ i in l, Smooth d.closed (A i)) ∧
  ∀ n : ℕ, ∀ ε > (0:ℝ), ∀ᶠ i in l, ∀ x ∈ d.closed,
    |c i| * ‖iteratedFDeriv ℝ n (A i) x‖ ≤ ε

lemma residual_small (hr : ResidualFlat d R) (hh : Tendsto h l (𝓝[>] 0))
    (K : ℝ) (hc : ∀ᶠ i in l, |c i| ≤ (h i ^ K)⁻¹) :
    SmallJets l d c (residual d R ∘ h) := by
  refine ⟨(hh.eventually (residual_flat hr).1).mono fun _ hi => (hi trivial).1,fun n ε he => ?_⟩
  filter_upwards [hc,hh.eventually (residual_bound hr n (K+1)),
    hh.eventually eventually_mem_nhdsWithin,(hh.mono_right nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds he)] with i hi hb hp ht x hx
  have h0 : 0 < h i := hp
  refine le_trans (mul_le_mul hi (hb x hx) (norm_nonneg _) (by positivity)) ?_
  rw [Real.rpow_add_one h0.ne',inv_mul_cancel_left₀ (by positivity)]
  exact le_of_lt ht

lemma SmallJets.diff (ha : SmallJets l d c A) (ht : Tendsto r l (𝓝 0)) (e : E N) :
    SmallJets l d (fun i => c i * r i) (Zoom.diff A e) := by
  let L : (E N →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ e
  have hu : Tendsto (fun i => |r i| * ‖L‖) l (𝓝 0) := by simpa using ht.abs.mul_const ‖L‖
  refine ⟨ha.1.mono fun i hi x hx => D_inf (hi x hx) _,fun j ε he => ?_⟩
  filter_upwards [ha.1,ha.2 (j+1) ε he,hu.eventually (Iio_mem_nhds zero_lt_one)] with i hi hb hr x hx
  change |c i * r i| * ‖iteratedFDeriv ℝ j (L ∘ fderiv ℝ (A i)) x‖ ≤ _
  rw [abs_mul,L.iteratedFDeriv_comp_left ((hi x hx).fderiv_right (m := ∞) (by simp)) (by simp)]
  refine le_trans (mul_le_mul_of_nonneg_left (L.norm_compContinuousMultilinearMap_le _)
    (by positivity)) ?_
  rw [norm_iteratedFDeriv_fderiv,← mul_assoc,mul_assoc |c i|]
  exact le_trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) (le_of_lt hr))
    (norm_nonneg _)) (hb x hx)



lemma SmallJets.value (ha : SmallJets l d c A) (hx : ∀ᶠ i in l, b i ∈ d.closed) :
    Tendsto (fun i => c i * A i (b i)) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [ha.2 0 (ε/2) (by positivity),hx] with i hi hb
  rw [Real.dist_eq,sub_zero,abs_mul]
  exact lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using hi _ hb) (half_lt_self he)

lemma SmallJets.sample_jets (ha : SmallJets l d c A) (W : Window l d a r) :
    BoundedJets l (sample a r c A) := by
  have hb : ∀ {A : ι → Field N} {c}, SmallJets l d c A → Bdd l (sample a r c A) := by
    intro A c hs R
    refine ⟨1,one_pos,?_⟩
    filter_upwards [hs.2 0 1 one_pos,W.inside R] with i hi hw x hx
    rw [sample,zoom,abs_mul]
    simpa [Real.norm_eq_abs] using hi _ (subset_closure (hw x hx))
  refine ⟨W.local_reg _ (ha.1.mono fun i hi x hx => hi _ (subset_closure hx)),fun n => ?_⟩
  induction n generalizing A c with
  | zero => exact hb ha
  | succ n ih =>
    refine ⟨hb ha,fun v => ?_⟩
    rw [sample_diff]
    exact ih (ha.diff W.zero v)

end Corner.Zoom

