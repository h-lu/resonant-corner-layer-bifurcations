module
public import Resonant.SeedSeries.Stable

@[expose] public noncomputable section
namespace Corner.SeedSeries
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {N n m k l i j : ℕ} {v : Normal} {R U : Family N} {a b c s r t h I : ℝ}
  {x y : E N} {f g u w χ : Line} {p q z : Field N} {O K : Set (E N)}
  {Y Z F G : E N → Line} {W : Coeff N}
open Shell ShellInvariant
variable {S T P : Field N → Prop} {J : Retraction v}
open NormalODE
variable {ρ : Field N}

def term (m : ℕ) (p : Field N) := (rho : Field N)^m * p
def factor (m : ℕ) (S : Field N → Prop) (p : Field N) := ∃ q, S q ∧ p = term m q
abbrev Tier (O : Set (E N)) (m : ℕ) (S : Field N → Prop) := Span O (factor m S)
abbrev Vanish (O : Set (E N)) (m : ℕ) := Tier O m (Smooth O)

lemma term_val (m : ℕ) (p : Field N) (x : E N) : term m p x = rho x ^ m * p x := rfl

lemma term_smooth (ho : Patch O) (hp : Smooth O p) (m : ℕ) : Smooth O (term m p) :=
  fun _ hx => ((ho.signed _ hx).pow _).mul (hp _ hx)

lemma term_zero (p : Field N) : term 0 p = p := by rw [term,pow_zero,one_mul]

lemma tier_atom (ho : Patch O) (hs : Stable O S) (hp : S p) (hf : Admissible f)
    (m : ℕ) : Tier O m S (tensor (term m p) f) :=
  Span.atom (term_smooth ho (hs.smooth hp) m) ⟨p,hp,rfl⟩ hf

lemma Tier.drop (hy : Tier O m S Y) (ho : Patch O) (hs : Stable O S) (hn : n ≤ m) :
    Tier O n S Y := by
  apply hy.lift
  rintro _ f hp ⟨q,hq,rfl⟩ hf
  refine Span.atom hp ⟨_,hs.times (ho.rho_rot.pow (m-n)) hq,?_⟩ hf
  rw [term,term,← mul_assoc,← pow_add,Nat.add_sub_of_le hn]

lemma Tier.erase (hy : Tier O m S Y) (hs : Stable O S) : Vanish O m Y := by
  apply hy.lift
  rintro _ f hp ⟨q,hq,rfl⟩ hf
  exact Span.atom hp ⟨q,hs.smooth hq,rfl⟩ hf

lemma Tier.product (hy : Tier O m S Y) (hz : Tier O n T Z)
    (ht : ∀ p q, S p → T q → P (p*q)) : Tier O (m+n) P (Y*Z) := by
  apply hy.mul hz
  rintro _ _ ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩
  refine ⟨p*q,ht p q hp hq,?_⟩
  rw [term,term,term,pow_add,mul_mul_mul_comm]

lemma Tier.radial_left (hy : Span O (Rot O) Y) (hz : Tier O m S Z) (hs : Stable O S) :
    Tier O m S (Y*Z) := by
  apply hy.mul hz
  rintro p _ hp ⟨q,hq,rfl⟩
  refine ⟨p*q,hs.times hp hq,?_⟩
  rw [term,term,mul_left_comm]

lemma Tier.radial_right (hy : Tier O m S Y) (hz : Span O (Rot O) Z) (hs : Stable O S) :
    Tier O m S (Y*Z) := by
  rw [mul_comm]
  exact Tier.radial_left hz hy hs

lemma Vanish.prod (hy : Vanish O m Y) (hz : Vanish O n Z) : Vanish O (m+n) (Y*Z) :=
  Tier.product hy hz fun _ _ hp hq _ hx => (hp _ hx).mul (hq _ hx)

lemma Tier.ray (hy : Tier O m (Quad O) Y) (hN : 3 ≤ N) (ho : Patch O)
    (hx : x ∈ sphere N) (hr : 0 < r) (ht : r • x ∈ O) (s : ℝ) :
    Y (r • x) s = quadrupole x * Y (r • pole N) s := by
  induction hy with
  | zero => simp
  | atom _ hp hf =>
    obtain ⟨q,hq,rfl⟩ := hp
    simp only [tensor,term_val,Pi.smul_apply,smul_eq_mul,hq.ray hN ho hx hr ht,
      rho,norm_smul,unit_iff.mp hx,unit_iff.mp (Harmonic.pole_mem (N := N) (by omega))]
    ring
  | add _ _ hi hj =>
    simp only [Pi.add_apply,hi,hj,mul_add]
  | congr _ he hi =>
    have heq : ‖r • x‖ = ‖r • pole N‖ := by
      rw [norm_smul,norm_smul,unit_iff.mp hx,unit_iff.mp (Harmonic.pole_mem (by omega))]
    have hp : r • pole N ∈ O := by rw [← Submodule.reflection_sub heq]; exact ho.symm _ ht
    rw [he ht,he hp,hi]

end Corner.SeedSeries
