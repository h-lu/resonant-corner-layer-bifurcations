module
public import Resonant.ShapeTaylor.Algebra

@[expose] public noncomputable section
namespace Corner.ShapeTaylor
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {v : Normal} {M : Cylinder} {P : Revolution} {Y : ℝ → Cylinder}
  {F G U : (ℝ × ℝ) → Line} {f g : Line} {a b x h c r s u t C B ε δ ρ η : ℝ}
  {n m j i : ℕ} {K : Set ℝ} {W : ShapeJets} {p : ℝ × ℝ}
  {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
open NormalODE ShapeAngle
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {O : Set X} {H J : X → Line} {b₀ b₁ : X → ℝ} {m₀ m₁ : ℤ}
  {V : Line}
open ShapeODE
variable {E₀ E₁ E₂ : Plane → ℝ → Line} {A : ℝ → Line} {I : Set ℝ} {S : ℕ → Profile}

def term (j : ℕ) (F : Profile) : Path := fun p s h => h^j * F p s
def trunc (j : ℕ) (S : ℕ → Profile) : Path := ∑ i ∈ Finset.range j, term i (S i)

lemma trunc_at (j : ℕ) (S : ℕ → Profile) (p : Plane) (s h : ℝ) :
    trunc j S p s h = ∑ i ∈ Finset.range j, h^i*S i p s := by
  simp only [trunc,Finset.sum_apply,term]

lemma trunc_next (j : ℕ) (S : ℕ → Profile) (p : Plane) (s h : ℝ) :
    trunc (j+1) S p s h = trunc j S p s h + h^j*S j p s := by
  rw [trunc_at,trunc_at,Finset.sum_range_succ]

lemma trunc_zero (j : ℕ) (S : ℕ → Profile) (p : Plane) (s : ℝ) :
    trunc (j+1) S p s 0 = S 0 p s := by
  rw [trunc_at,Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    rw [zero_pow hi,zero_mul]
  simp

lemma power (j k : ℕ) : iteratedDeriv k (fun h : ℝ => h^j) 0 =
    if k = j then (j.factorial:ℝ) else 0 := by
  rw [iteratedDeriv_pow]
  rcases lt_trichotomy k j with hl|rfl|hl
  · rw [ite_eq_right hl.ne,zero_pow (by omega),mul_zero]
  · simp [Nat.descFactorial_self]
  rw [ite_eq_right hl.ne',Nat.descFactorial_eq_zero_iff_lt.mpr hl,Nat.cast_zero,zero_mul]

lemma term_order (ho : IsOpen K) (hf : Growing K (m₀+j) F) : Orderly K m₀ (term j F) := by
  refine ⟨fun _ _ _ => (contDiffAt_id.pow _).mul contDiffAt_const,fun k => ?_⟩
  by_cases he : k = j
  · subst k
    apply (hf.scale_by ho j.factorial).congr ho
    intro p _ s
    change iteratedDeriv j (fun h : ℝ => h^j * F p s) 0 = _
    rw [iteratedDeriv_mul_const_field (fun h : ℝ => h^j),power,ite_eq_left rfl]
  apply (Growing.zero K _).congr ho
  intro p _ s
  change iteratedDeriv k (fun h : ℝ => h^j * F p s) 0 = 0
  rw [iteratedDeriv_mul_const_field (fun h : ℝ => h^j),power,ite_eq_right he,zero_mul]

lemma trunc_order (ho : IsOpen K) (hs : ∀ i < j, Growing K (m₀+i) (S i)) :
    Orderly K m₀ (trunc j S) :=
  Orderly.sum ho fun i hi => term_order ho (hs i (Finset.mem_range.mp hi))

lemma factor_order (ho : IsOpen K) (j : ℕ) :
    Orderly K (-(j:ℤ)) (fun _ _ h => h^j) := by
  have hx : Growing K (-(j:ℤ)+j) (fun _ _ => 1) := by
    rw [neg_add_cancel]
    exact Growing.constant K 1
  have hd := term_order ho hx
  unfold term at hd
  simpa only [mul_one] using hd

lemma first_order (ho : IsOpen K) : Orderly K (-1) (fun _ _ h => h) := by
  simpa only [pow_one,Nat.cast_one] using factor_order ho 1

end Corner.ShapeTaylor
