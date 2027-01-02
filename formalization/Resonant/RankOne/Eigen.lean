module
public import Resonant.RankOne.Model
public import Resonant.Reduce.Real
public import Resonant.Scalar.Response

@[expose] public noncomputable section
namespace Corner.RankOne
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 380000
variable {N : ℕ} {d : Data N} {y : E N} {r C h : ℝ}
open Physical Nonlinear Folds Reduce Crossing Away Isolate
variable {B : Base N} {f g φ ψ : Field N} {u v w p q z : X B} {U F : Family N}
    {a b c k t ε s x : ℝ} {i j n : ℕ}
variable {ι : Type} {R : Regime ι} {H : ℕ → ℝ} {τ : ι → ℝ} {L A₀ : ℝ}
   {I : ι → ℕ} {V₁ P₁ Q₁ W₁ : ι → X B} {α β κ : ι → ℝ} {flat : Bool}
variable {D T m : ℝ} {V : Normal} {Ω : Set (E N)} {M : ℕ} {θ : ℝ}


variable {μ : ℝ} {y : X B}

lemma LineAt.eigen (m : LineAt h p b v r) (hp : p = pot (h^3) u)
    (he : y = v + right h p b v (μ • y - (2:ℝ) • (w*y)))
    (hl : μ = b + 2 * pair B v (w*y)) :
    y ≠ 0 ∧ Acts h (u + h • w) y (μ • y) := by
  let q := μ • y - (2:ℝ) • (w*y)
  have hy : pair B v y = 1 := by
    conv_lhs => rw [he]
    rw [map_add,m.orth,m.unit,add_zero]
  refine ⟨fun hz => one_ne_zero (hy.symm.trans (by rw [hz,map_zero])),?_⟩
  have hq : pair B v q = b := by
    unfold q
    rw [map_sub,map_smul,map_smul,
      smul_eq_mul,smul_eq_mul,hy,mul_one]
    exact sub_eq_iff_eq_add.mpr hl
  have ha := (m.mode hp).add (m.equation hp q)
  rw [← he,remove_apply,hq,add_sub_cancel] at ha
  have hh := ha.shift w
  unfold q at hh
  rwa [sub_add_cancel] at hh

lemma occurs_of_acts (A : Resolution B h f) (hy : y ≠ 0)
    (he : Acts h A.base y (μ • y)) : ∃ j, A.val j = μ := by
  by_contra! hn
  apply hy
  apply A.total
  intro j
  have hv := A.diagonal he j
  rw [map_smul,smul_eq_mul] at hv
  exact (mul_eq_mul_right_iff.mp hv.symm).resolve_left (hn _)

lemma occurs_of_level (A : Resolution B h f) (hl : Level B.d h f μ) :
    ∃ j, A.val j = μ := by
  obtain ⟨φ,hφ⟩ := hl
  have hn : 1 ≤ (A.val ⁻¹' {μ}).ncard :=
    (A.count bddAbove_singleton).2 ⟨fun _ => μ,fun _ => φ,fun _ => ⟨rfl,hφ⟩,
      fun _ _ hij => (hij (Subsingleton.elim ..)).elim⟩
  exact (Set.ncard_pos (A.finite bddAbove_singleton)).mp hn

lemma eigen_level (hh : 0 < h) (hf : ClassicalField B.d f) (hu : Realizes B f u)
    (hy : y ≠ 0) (he : Acts h u y (μ • y)) : Level B.d h f μ := by
  obtain ⟨A⟩ := resolution B hh hf
  have hu' : A.base = u := ContinuousMap.ext fun x => (A.base_eq x).symm.trans (hu x)
  rw [← hu'] at he
  obtain ⟨i,rfl⟩ := occurs_of_acts A hy he
  exact ⟨_,A.mode i⟩


lemma LineAt.level (m : LineAt h p b v r) (hp : p = pot (h^3) u)
    {e : X B} {δ x : ℝ} (hd : 0 < δ) (hm : 0 < moment v)
    (hz : ScalarModel.Valid (ScalarModel.args δ (moment v) b (right h p b v) v e (pair B v) x))
    (hf : ClassicalField B.d f)
    (hu : Realizes B f (u + h • wave (δ^4) (right h p b v) v e x)) :
    Level B.d h f (moment v * δ^5 * ScalarModel.branch
      (ScalarModel.args δ (moment v) b (right h p b v) v e (pair B v) x)) := by
  have he := ScalarModel.direction_eq hd.ne' hz
  dsimp only at he
  rw [ScalarModel.physical_eq] at he
  have hl := ScalarModel.spectral_eq hd.ne' hm.ne'
    (show pair B v (v^2) = moment v by rw [sq]; rfl) hz
  have hv := m.eigen hp he hl
  exact eigen_level m.time hf hu hv.1 hv.2

end Corner.RankOne
