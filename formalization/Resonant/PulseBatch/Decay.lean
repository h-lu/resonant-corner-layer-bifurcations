module
public import Resonant.PulseBatch.Rules

@[expose] public noncomputable section
namespace Corner.PulseBatch
open Set Filter Topology Metric
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open RefBuild PulseScale
variable {N n i j k l : ℕ} {ι : Type} {K O S : Set (E N)} {x y : E N}
  {ρ p q : Field N} {a b c h r s t A B C : ℝ} {o : Option (Fin N)}
  {u v : Family N}
open PulseBatch
variable {f g w z : Batch ι N} {α : Letter N} {e : ι}

/-- Constants are uniform over the index set. Derivatives are evaluated at
the base point of each line. Joint regularity holds on the entire line. -/
def Decay (K : Set (E N)) (ρ : Field N) (a : ℝ) (f : Batch ι N) :=
  ∀ m : ℕ, ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ e, ∀ x ∈ K,
    |f e 0 h x| ≤ (C * h^a) * |ρ x|^m

def Grade (K : Set (E N)) (ρ : Field N) : ℕ → ℝ → Batch ι N → Prop
  | 0, a, f => Ready K f ∧ Decay K ρ a f
  | n+1, a, f => Grade K ρ n a f ∧ ∀ α, Grade K ρ n a (act α f)

def Fast (K : Set (E N)) (ρ : Field N) (a : ℝ) (f : Batch ι N) :=
  ∀ n, Grade K ρ n a f

abbrev Uniform (K : Set (E N)) (a : ℝ) (f : Batch ι N) := Fast K 1 a f

lemma Decay.bound (hf : Decay K ρ a f) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ e, ∀ x ∈ K, |f e 0 h x| ≤ C*h^a := by
  simpa only [pow_zero,mul_one] using hf 0

lemma Decay.plain (hf : Decay K ρ a f) : Decay K 1 a f := by
  intro m
  simpa only [Pi.one_apply,abs_one,one_pow,mul_one] using hf.bound

lemma Decay.congr (hf : Decay K ρ a f) (he : LocalEq K f g) : Decay K ρ a g := by
  intro m
  obtain ⟨A,hA,ha⟩ := hf m
  refine ⟨A,hA,?_⟩
  filter_upwards [ha,he] with h ha he e x hx
  rw [show g e 0 h x = f e 0 h x from (he e 0 x hx).eq_of_nhds.symm]
  exact ha e x hx

lemma Decay.lower (hf : Decay K ρ a f) (hb : b ≤ a) : Decay K ρ b f := by
  intro m
  obtain ⟨A,hA,ha⟩ := hf m
  refine ⟨A,hA,?_⟩
  filter_upwards [ha,small] with h ha hh e x hx
  exact (ha e x hx).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2.le hb) hA.le)
    (by positivity))

lemma Decay.add (hf : Decay K ρ a f) (hg : Decay K ρ a g) : Decay K ρ a (f+g) := by
  intro m
  obtain ⟨A,hA,ha⟩ := hf m
  obtain ⟨B,hB,hb⟩ := hg m
  refine ⟨A+B,add_pos hA hB,?_⟩
  filter_upwards [ha,hb] with h ha hb e x hx
  rw [add_mul,add_mul]
  exact (abs_add_le ..).trans (add_le_add (ha e x hx) (hb e x hx))

lemma Decay.mul (hf : Decay K ρ a f) (hg : Decay K p b g) : Decay K ρ (a+b) (f*g) := by
  intro m
  obtain ⟨A,hA,ha⟩ := hf m
  obtain ⟨B,hB,hb⟩ := hg.bound
  refine ⟨A*B,mul_pos hA hB,?_⟩
  filter_upwards [ha,hb,small] with h ha hb hh e x hx
  simp only [Pi.mul_apply,abs_mul,Real.rpow_add hh.1]
  exact (mul_le_mul (ha e x hx) (hb e x hx) (abs_nonneg _) ((abs_nonneg _).trans
    (ha e x hx))).trans_eq (by ring)

lemma Decay.multiplier (hf : Decay K ρ a f) (hu : Weak K ρ b u) :
    Decay K ρ (b+a) (lift u * f) := by
  intro m
  obtain ⟨n,A,hA,ha⟩ := hu
  obtain ⟨B,hB,hb⟩ := hf (n+m)
  refine ⟨A*B,mul_pos hA hB,?_⟩
  filter_upwards [ha,hb,small] with h ha hb hh e x hx
  have hv := ha x hx
  simp only [Pi.mul_apply,Pi.pow_apply,fixed,abs_mul,abs_pow] at hv
  simp only [Pi.mul_apply,lift,abs_mul,Real.rpow_add hh.1]
  calc
    _ ≤ |u h x| * (B * h^a * |ρ x|^(n+m)) :=
      mul_le_mul_of_nonneg_left (hb e x hx) (abs_nonneg _)
    _ = (|ρ x|^n * |u h x|) * (B * h^a * |ρ x|^m) := by rw [pow_add]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hv (show 0 ≤ B * h^a * |ρ x|^m by
      have := hh.1; positivity)).trans_eq (by ring)


end Corner.PulseBatch
