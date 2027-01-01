module
public import Resonant.Rayleigh.Synthesis

@[expose] public noncomputable section
namespace Corner.Rayleigh
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {P Q : Problem S} {R : Resolution P} {D : Resolution Q}
  {u w y : graph S.A} {A B T : Op S} {k i j n m : ℕ}
  {a b c h s t C K r δ ρ ε : ℝ} {M : Cylinder} {v : Normal} {L : Levels}

lemma energy_synth (R : Resolution P) (I : Finset ℕ) (c : ℕ → ℂ) :
    energy P.T (synth R I c) = ∑ j ∈ I, R.val j * ‖c j‖^2 :=
  pairing R I c (fun _ hj => read R I c hj)

lemma upper (R : Resolution P) (I : Finset ℕ) (c : ℕ → ℂ)
    (hb : ∀ j ∈ I, R.val j ≤ a) : energy P.T (synth R I c) ≤ a * mass (synth R I c) := by
  rw [energy_synth,mass_synth,Finset.mul_sum]
  exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hb _ hj) (sq_nonneg _)

lemma mass_eq (w : graph S.A) : (⟪J S.A w,J S.A w⟫_ℂ).re = mass w := by
  rw [inner_self_eq_norm_sq_to_K]
  change ((‖J S.A w‖:ℂ)^2).re = _
  rw [← Complex.ofReal_pow,Complex.ofReal_re]
  rfl

lemma projection (R : Resolution P) (I : Finset ℕ) (w : graph S.A) :
    let c := fun i => ⟪R.basis i,J S.A w⟫_ℂ
    let u := synth R I c
    energy P.T (w-u) = energy P.T w - energy P.T u ∧
    mass (w-u) = mass w - mass u := by
  intro c u
  have he : (⟪u,P.T w⟫_ℂ).re = energy P.T u :=
    (pairing R I c (fun _ _ => rfl)).trans (energy_synth R I c).symm
  have hm : (⟪J S.A u,J S.A w⟫_ℂ).re = mass u :=
    (mass_pair R I c (fun _ _ => rfl)).trans (mass_synth R I c).symm
  constructor
  · simp only [energy,map_sub,inner_sub_left,inner_sub_right,Complex.sub_re]
    rw [hermitian P w u,he]
    simp [energy]
  · rw [← mass_eq,map_sub,inner_sub_left,inner_sub_right,inner_sub_right]
    simp only [Complex.sub_re,mass_eq,← inner_conj_symm (𝕜 := ℂ) (J S.A w) (J S.A u),
      Complex.conj_re,hm]
    ring

lemma lower (R : Resolution P) (w : graph S.A)
    (hc : ∀ i, R.val i < a → ⟪R.basis i,J S.A w⟫_ℂ = 0) :
    a * mass w ≤ energy P.T w := by
  let c := fun i => ⟪R.basis i,J S.A w⟫_ℂ
  have hlim : Tendsto (fun n => mass (synth R (Finset.range n) c)) atTop (𝓝 (mass w)) := by
    simp only [mass_synth]
    exact (sq_sum R.basis (J S.A w)).tendsto_sum_nat
  have ht := (hlim.const_mul a).sub ((hlim.const_sub (mass w)).const_mul P.shift)
  rw [sub_self,mul_zero,sub_zero] at ht
  refine le_of_tendsto' ht fun n => ?_
  let u := synth R (Finset.range n) c
  have hs : a * mass u ≤ energy P.T u := by
    unfold u
    rw [energy_synth,mass_synth,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rcases lt_or_ge (R.val i) a with h|h
    · simp [c,hc i h]
    exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
  have hp : 0 ≤ energy P.T (w-u) + P.shift * mass (w-u) :=
    (mul_nonneg P.pos.le (sq_nonneg _)).trans (P.bound _)
  obtain ⟨he,hm⟩ := projection R (Finset.range n) w
  change energy _ (w-u) = _ - energy _ u at he
  change mass (w-u) = _ - mass u at hm
  rw [he,hm] at hp
  change a * mass u - P.shift * (mass w - mass u) ≤ _
  linarith only [hp,hs]

end Corner.Rayleigh
