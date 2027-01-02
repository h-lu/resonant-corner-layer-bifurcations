module
public import Resonant.PulseBatch.Estimates
public import Resonant.Reference.Partial

@[expose] public noncomputable section
namespace Corner.PulseSum
open Set Filter Topology Metric
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open RefBuild PulseScale
variable {N n i j k l : ℕ} {ι : Type} {K O S : Set (E N)} {x y : E N}
  {ρ p q : Field N} {a b c h r s t A B C : ℝ} {o : Option (Fin N)}
  {u v : Family N}
open PulseBatch
variable {f g w z : Batch ι N} {α : PulseBatch.Letter N} {e : ι}
variable {F G : ℕ → Batch ι N} {θ : Line} {m : ℕ} {δ : ℕ → ℝ}

/-- Joint smoothness and a finite norm of words on a fixed scale. -/
def Jet (K : Set (E N)) (h : ℝ) : ℕ → ℝ → Batch ι N → Prop
  | 0, C, f => At K h f ∧ ∀ e, ∀ x ∈ K, |f e 0 h x| ≤ C
  | n+1, C, f => Jet K h n C f ∧ ∀ α, Jet K h n C (act α f)

lemma Jet.reg (hj : Jet K h k C f) : At K h f := by
  induction k with
  | zero => exact hj.1
  | succ _ ih => exact ih hj.1

lemma Jet.mono (hj : Jet K h k C f) (hC : C ≤ A) : Jet K h k A f := by
  induction k generalizing f with
  | zero => exact ⟨hj.1,fun e x hx => (hj.2 e x hx).trans hC⟩
  | succ _ ih => exact ⟨ih hj.1,fun α => ih (hj.2 α)⟩

lemma Jet.down (hj : Jet K h k C f) (hi : i ≤ k) : Jet K h i C f := by
  induction hi with
  | refl => exact hj
  | step _ ih => exact ih hj.1

lemma Jet.congr (hj : Jet K h k C f) (he : PulseBatch.Same K h f g) : Jet K h k C g := by
  induction k generalizing f g with
  | zero =>
    exact ⟨hj.1.congr he,fun e _ hx =>
      (congrArg abs (he e 0 _ hx).eq_of_nhds.symm).trans_le (hj.2 e _ hx)⟩
  | succ _ ih => exact ⟨ih hj.1 he,fun α => ih (hj.2 α) (he.act α)⟩

lemma zero_jet (K : Set (E N)) (h : ℝ) (k : ℕ) : Jet K h k 0 (0 : Batch ι N) := by
  induction k with
  | zero => exact ⟨fun _ _ _ _ => contDiffAt_const,fun _ _ _ => by simp⟩
  | succ k ih =>
    refine ⟨ih,fun α => ?_⟩
    rw [show act α (0 : Batch ι N) = 0 by
      rcases α with _|(_|i) <;> ext <;> simp [act,actD,NormalODE.df]]
    exact ih

lemma Jet.add (hf : Jet K h k A f) (hg : Jet K h k B g) : Jet K h k (A+B) (f+g) := by
  induction k generalizing f g with
  | zero => exact ⟨hf.1.add hg.1,fun e _ hx =>
      (abs_add_le ..).trans (add_le_add (hf.2 e _ hx) (hg.2 e _ hx))⟩
  | succ k ih =>
    exact ⟨ih hf.1 hg.1,fun α => (ih (hf.2 α) (hg.2 α)).congr (hf.reg.act_add hg.reg α).symm⟩

lemma Jet.mul (hf : Jet K h k A f) (hg : Jet K h k B g)
    (ha : 0 ≤ A) (hb : 0 ≤ B) : Jet K h k (2^k*A*B) (f*g) := by
  induction k generalizing f g with
  | zero =>
    refine ⟨hf.1.mul hg.1,fun e x hx => ?_⟩
    simp only [pow_zero,one_mul,Pi.mul_apply,abs_mul]
    exact mul_le_mul (hf.2 e _ hx) (hg.2 e _ hx) (abs_nonneg _) ha
  | succ k ih =>
    refine ⟨(ih hf.1 hg.1).mono (by rw [pow_succ]; nlinarith [show 0 ≤ 2^k*A*B by positivity]),
      fun α => ?_⟩
    have hh := (ih (hf.2 α) hg.1).add (ih hf.1 (hg.2 α))
    rw [show 2^(k+1)*A*B = 2^k*A*B+2^k*A*B by ring]
    exact hh.congr (hf.reg.act_mul hg.reg α).symm

lemma of_jet (hu : FiniteJet K h k A u) (ha : 0 ≤ A) (hx : x ∈ K) :
    Jet {x} h k A (PulseBatch.lift u : Batch ι N) := by
  induction k generalizing u with
  | zero =>
    refine ⟨?_,?_⟩
    · rintro e t y rfl
      exact (hu.1 y hx).comp (f := fun z : Point N => (z.1.2,z.2)) ((t,h),y)
        (contDiffAt_fst.snd.prodMk contDiffAt_snd)
    rintro e y rfl
    exact hu.2 y hx
  | succ k ih =>
    refine ⟨ih hu.1,fun α => ?_⟩
    cases α with
    | none =>
      rw [lift_time]
      exact (zero_jet _ _ _).mono ha
    | some o => exact ih (hu.2 o)


end Corner.PulseSum
