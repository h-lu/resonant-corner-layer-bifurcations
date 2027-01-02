module
public import Resonant.RootMotion.Inertia

@[expose] public noncomputable section
namespace Corner.RootMotion
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {N k n m j l i o : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G : ℝ → E k → E k}
    {a b c s t r A B C H ε δ η ρ p θ T : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
    {d : Data N} {f g : Field N} {U : Family N} {χ : ClusterChart N k}
open Module Reduce
open PhaseIndex (Sym index nullity)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

lemma robust (D : V →ₗ[ℝ] E k) (W : Submodule ℝ V)
    (hp : ∀ v ∈ W, v ≠ 0 → 0 < c * ⟪J (D v), D v⟫) :
    ∀ᶠ K in 𝓝 J, ∀ v ∈ W, v ≠ 0 → 0 < c * ⟪K (D v), D v⟫ := by
  have ht : ∀ᶠ K in 𝓝 J, ∀ v ∈ Metric.sphere (0:V) 1 ∩ (W : Set V), 0 < c * ⟪K (D v), D v⟫ := by
    apply ((isCompact_sphere (0:V) 1).inter_right W.closed_of_finiteDimensional
      ).eventually_forall_of_forall_eventually
    intro v hv
    have hv' : v ≠ 0 := by
      have h := hv.1
      rintro rfl
      simp at h
    have hd := D.continuous_of_finiteDimensional
    have hc : Continuous (fun p : (E k →L[ℝ] E k) × V => c * ⟪p.1 (D p.2),D p.2⟫) := by
      fun_prop
    exact (hc.tendsto (J,v)).eventually (lt_mem_nhds (hp v hv.2 hv'))
  filter_upwards [ht] with K hK v hv hn
  have hp' := hK (‖v‖⁻¹ • v)
    ⟨by rw [mem_sphere_zero_iff_norm]; exact norm_smul_inv_norm hn,W.smul_mem _ hv⟩
  rw [map_smul,map_smul,real_inner_smul_left,real_inner_smul_right,
    mul_left_comm c,mul_left_comm c] at hp'
  exact pos_of_mul_pos_right (pos_of_mul_pos_right hp' (by positivity)) (by positivity)

lemma stable (h : FiniteInertia J n 0) :
    ∀ᶠ K in 𝓝 J, ∀ i j, FiniteInertia K i j → i = n := by
  have hi := injective h
  obtain ⟨hs,rfl,_⟩ := PhaseIndex.get h
  have ha := robust (J := J) (c := -1) (Negative.write hs) ⊤
    (fun _ _ hv => by simpa using Negative.negative hs hv)
  have hb := robust (J := J) (c := 1) (LinearMap.id : E k →ₗ[ℝ] E k)
    (LinearMap.ker (Negative.read hs)) (fun u hu hne => by simpa using positive hs hi u hne hu)
  filter_upwards [ha,hb] with K h₁ h₂ i j hk
  obtain ⟨ht,rfl,_⟩ := PhaseIndex.get hk
  apply le_antisymm
  · refine (PhaseIndex.upper ht (Negative.read hs) ?_).trans_eq (Negative.rank hs)
    intro z hz
    by_cases h : z = 0
    · simp [h]
    simpa using (h₂ z hz h).le
  refine (Negative.rank hs).symm.trans_le (PhaseIndex.lower ht (Negative.write hs) ?_)
  intro z hz
  simpa using h₁ z (Submodule.mem_top) hz

end Corner.RootMotion
