module
public import Resonant.SeedSeries.Power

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

lemma mix_term (ho : Patch O) (hs : Stable O S) (hp : S p) (hf : Admissible f) (m : ℕ) :
    Tier O m S (tensor (term m (mix p)) f) := by
  have h₁ := tier_atom ho hs (hs.times ho.curv_rot hp) hf m
  have h₂ := tier_atom ho hs (hs.d hp) (hf.smul 2) m
  refine (h₁.add h₂).congr fun x _ => ?_
  ext t
  simp only [tensor,term_val,mix,Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.mul_apply]
  ring

lemma mix_high (ho : Patch O) (hs : Stable O S) (hp : S p) (hf : Admissible f) (m : ℕ) :
    Tier O (m+1) S (tensor (mix (term (m+1) p)) f -
      tensor (term m p) ((2*((m+1:ℕ):ℝ)) • f)) := by
  refine (mix_term ho hs hp hf (m+1)).congr fun x hx => ?_
  ext t
  simp only [tensor,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mix_formula ho (hs.smooth hp) hx m]
  ring

lemma lap_high (ho : Patch O) (hs : Stable O S) (hp : S p) (hf : Admissible f) (m : ℕ) :
    Tier O (m+1) S (tensor (Lap (term (m+2) p)) f -
      tensor (term m p) ((((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)) • f)) := by
  have h₁ := tier_atom ho hs (hs.lap hp) hf (m+2)
  have h₂ := mix_term ho hs hp (hf.smul ((m+2:ℕ):ℝ)) (m+1)
  refine ((h₁.drop ho hs (Nat.le_succ _)).add h₂).congr fun x hx => ?_
  ext t
  simp only [tensor,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.add_apply,
    lap_formula ho (hs.smooth hp) hx m]
  ring

lemma mix_order (ho : Patch O) (hs : Stable O S) (hp : S p) (hf : Admissible f) (m : ℕ) :
    Tier O (m-1) S (tensor (mix (term m p)) f) := by
  cases m with
  | zero =>
    rw [term_zero]
    simpa only [term_zero] using mix_term ho hs hp hf 0
  | succ m =>
    have he := (mix_high ho hs hp hf m).drop ho hs (Nat.le_succ m)
    simpa only [sub_add_cancel] using! he.add
      (tier_atom ho hs hp (hf.smul (2*((m+1:ℕ):ℝ))) m)

lemma lap_order (ho : Patch O) (hs : Stable O S) (hp : S p) (hf : Admissible f) (m : ℕ) :
    Tier O (m-2) S (tensor (Lap (term m p)) f) := by
  match m with
  | 0 =>
    rw [term_zero]
    simpa only [term_zero] using tier_atom ho hs (hs.lap hp) hf 0
  | 1 =>
    have h₁ := tier_atom ho hs (hs.lap hp) hf 1
    have h₂ := mix_term ho hs hp hf 0
    refine ((h₁.drop ho hs (Nat.zero_le _)).add h₂).congr fun x hx => ?_
    ext t
    rw [term_succ,term_zero,term_succ,term_zero,term_zero]
    simp only [tensor,Pi.smul_apply,smul_eq_mul,Pi.add_apply,
      lap_step (ho.ne hx) (hs.smooth hp _ hx),Pi.mul_apply]
    ring
  | m+2 =>
    have he := (lap_high ho hs hp hf m).drop ho hs (Nat.le_succ m)
    simpa only [sub_add_cancel] using! he.add
      (tier_atom ho hs hp (hf.smul (((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ))) m)

end Corner.SeedSeries
