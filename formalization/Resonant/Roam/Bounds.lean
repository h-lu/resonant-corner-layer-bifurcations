module
public import Resonant.Roam.Strip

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

lemma Sheet.strip_bounds (J : Sheet v S R) (hv : Calibrated v) (ho : Orders M θ) :
    ∀ᶠ B in atTop, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ d ∈ S, ∀ D, Label d D → ∀ u, Solves d t u →
      SupLE d (u - R d D t) (t^(1+m₀ M θ)) → ∀ y ∈ d.surface, ∀ r : ℝ, |r| < d.r₀ → ∀ j ≤ M,
        covNorm d (traceError d u r) j y ≤ B*t^(1-θ*j) := by
  suffices hb : ∀ᶠ B in atTop, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ j : Fin (M+1),
      ∀ d ∈ S, ∀ D, Label d D → ∀ u, Solves d t u → SupLE d (u - R d D t) (t^(1+m₀ M θ)) → ∀ y ∈ d.surface,
        ∀ r : ℝ, |r| < d.r₀ → covNorm d (traceError d u r) j y ≤ B*t^(1-θ*j.val) by
    filter_upwards [hb] with B hb
    filter_upwards [hb] with t ht d hpi D hD f hf hc z hz r hr j hj
    exact ht ⟨j,Nat.lt_succ_of_le hj⟩ d hpi D hD f hf hc z hz r hr
  simp_rw [eventually_all]
  intro j
  obtain ⟨C,hC,hb⟩ := J.strip_rate (m_pos ho) j
  obtain ⟨K,hD',he⟩ := J.ref_trace_bound hv j
  filter_upwards [eventually_ge_atTop (C+K)] with B hB
  filter_upwards [hb,he,J.smooth,Ioo_mem_nhdsGT one_pos] with t ht he hs hp d hpi D hD f hf hc z hz r hr
  have hd := J.geom hpi
  have h1 := trace_around hd hz hr (interior_smooth hd hf)
  have h2 := trace_around hd hz hr (f := R d D t) (fun _ hx => (hs _ hpi _ hD).2 _ (subset_closure hx))
  have h3 := ht d hpi D hD f hf hc z hz r hr
  rw [restrict_sub] at h3
  refine (cov_triangle hd hz h1 h2 j).trans ((add_le_add h3 (he d hpi D hD z hz r hr)).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg hp.1.le _))
  rw [add_mul]
  have hj : (j.val:ℝ) ≤ M := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  apply add_le_add (mul_le_mul_of_nonneg_left _ hC.le) (mul_le_mul_of_nonneg_left _ hD'.le)
  · apply Real.rpow_le_rpow_of_exponent_ge hp.1 hp.2.le
    unfold m₀
    linarith [mul_le_mul_of_nonneg_left hj (sub_nonneg.mpr ho.2.2.le)]
  · have hθ := ho.2.1
    simpa using Real.rpow_le_rpow_of_exponent_ge hp.1 hp.2.le
      (show 1-θ*j.val ≤ (1:ℝ) from sub_le_self _ (by positivity))

end Corner.Roam
