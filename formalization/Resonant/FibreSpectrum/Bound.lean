module
public import Resonant.FibreSpectrum.Slice

@[expose] public noncomputable section
namespace Corner.FibreSpectrum
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Cluster
variable {N k n m j : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k} {β : Weight B}
open FibreAction
variable {D : Symmetries B} {A : Spectrum β U h} {i : ℕ}

lemma separate (A : Spectrum β U h) (ha : 0 < a) (hp : Acts h A.base v (β.density*p))
    (hz : ∀ i, |A.val i| ≤ a → A.coeff i v = 0) :
    a * ‖emb B (β.inv*v)‖ ≤ ‖emb B (β.inv*p)‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow]
  refine hasSum_le (fun i => ?_) ((A.sum_sq _).mul_left (a^2)) (A.sum_sq _)
  by_cases hi : |A.val i| ≤ a
  · rw [hz i hi,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact sq_nonneg _
  rw [A.weighted hp i,mul_pow]
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ ha.le (le_of_not_ge hi) 2).trans_eq
    (sq_abs _)) (sq_nonneg _)

lemma normalize (hc : 0 < a) (hv : v ≠ 0) (β : Weight B) :
    ∃ t : ℝ, a * β.mass (t • v) (t • v) = 1 := by
  have hp := mul_pos hc (β.mass_pos hv)
  refine ⟨(Real.sqrt (a * β.mass v v))⁻¹,?_⟩
  simp only [map_smul,smul_apply,smul_eq_mul]
  have hr := Real.sqrt_pos.mpr hp
  field_simp
  rw [Real.sq_sqrt hp.le]

def Eigenfamily (D : Symmetries B) (β : Weight B) (u : X B) (h a t : ℝ)
    (L : Fin m → ℝ) (W : Fin m → X B) :=
  (∀ i, W i ∈ D.fixed ∧ |L i| ≤ a ∧ Eigen β h u (L i) (W i)) ∧
  ∀ i j, t * β.mass (W i) (W j) = if i = j then 1 else 0

def Surplus (D : Symmetries B) (β : Weight B) (u : X B) (h a : ℝ) (k : ℕ) :=
  ∀ m ≤ k, ∀ W : Fin m → X B, ∃ v ∈ D.fixed, ∃ p,
    Acts h u v (β.density*p) ∧ (∀ i, β.mass v (W i) = 0) ∧
    ‖emb B (β.inv*p)‖ < a * ‖emb B (β.inv*v)‖

lemma next (hb : β.vec ∈ D.fixed) (hu : A.base ∈ D.fixed) (ha : 0 < a)
    (ht : 0 < t) (hh : Surplus D β A.base h a k) (hm : m ≤ k)
    {L : Fin m → ℝ} {W : Fin m → X B} (hf : Eigenfamily D β A.base h a t L W) :
    ∃ b, ∃ v ∈ D.fixed, |b| ≤ a ∧ Eigen β h A.base b v ∧ t * β.mass v v = 1 ∧
      ∀ i, β.mass v (W i) = 0 := by
  obtain ⟨w,hw,p,hp,h₀,h₁⟩ := hh m hm W
  have hx : ∃ i, |A.val i| ≤ a ∧ A.coeff i w ≠ 0 := by
    by_contra! hn
    exact h₁.not_ge (separate A ha hp hn)
  obtain ⟨i,hi,hn⟩ := hx
  have hne : projection A (A.val i) w ≠ 0 := by
    intro he
    apply hn
    simpa [coord] using congrArg (A.coeff i) he
  obtain ⟨s,hs⟩ := normalize ht hne β
  refine ⟨_,_,D.fixed.smul_mem s (fixed hb hu hw (A.val i)),hi,
    (eigen A _ _).smul _,hs,?_⟩
  intro j
  have he := (hf.1 j).2.2
  rw [map_smul,smul_apply,smul_eq_mul]
  by_cases h' : A.val i = L j
  · rw [h',detects A w he,h₀, mul_zero]
  rw [(eigen A _ _).orthogonal he A.setup.pos h',mul_zero]

theorem build (hb : β.vec ∈ D.fixed) (hu : A.base ∈ D.fixed) (ha : 0 < a)
    (ht : 0 < t) (hh : Surplus D β A.base h a k) :
    ∃ L : Fin (k+1) → ℝ, ∃ W, Eigenfamily D β A.base h a t L W := by
  suffices ∀ n ≤ k+1, ∃ L : Fin n → ℝ, ∃ W, Eigenfamily D β A.base h a t L W from
    this _ le_rfl
  intro n
  induction n with
  | zero =>
    exact fun _ => ⟨Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ n ih =>
    intro hn
    obtain ⟨L,W,hf⟩ := ih (by omega)
    obtain ⟨b,v,hv,hl,he,hi,ho⟩ := next hb hu ha ht hh (Nat.le_of_succ_le_succ hn) hf
    refine ⟨Fin.cons b L,Fin.cons v W,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact ⟨hv,hl,he⟩
      | succ i => simpa using hf.1 i
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · simpa using hi
    · simp [ho,Ne.symm (Fin.succ_ne_zero _)]
    · simp [β.comm _ v,ho]
    · simpa using hf.2 _ _

end Corner.FibreSpectrum
