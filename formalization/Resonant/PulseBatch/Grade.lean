module
public import Resonant.PulseBatch.Decay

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

lemma Grade.ready (hf : Grade K ρ n a f) : Ready K f := by
  induction n with
  | zero => exact hf.1
  | succ _ ih => exact ih hf.1

lemma Grade.plain (hf : Grade K ρ n a f) : Grade K 1 n a f := by
  induction n generalizing f with
  | zero => exact ⟨hf.1,hf.2.plain⟩
  | succ _ ih => exact ⟨ih hf.1,fun α => ih (hf.2 α)⟩

lemma Grade.lower (hf : Grade K ρ n a f) (hb : b ≤ a) : Grade K ρ n b f := by
  induction n generalizing f with
  | zero => exact ⟨hf.1,hf.2.lower hb⟩
  | succ _ ih => exact ⟨ih hf.1,fun α => ih (hf.2 α)⟩

lemma Grade.congr (hf : Grade K ρ n a f) (he : LocalEq K f g) : Grade K ρ n a g := by
  induction n generalizing f g with
  | zero => exact ⟨hf.1.congr he,hf.2.congr he⟩
  | succ _ ih => exact ⟨ih hf.1 he,fun α => ih (hf.2 α) (he.act _)⟩

lemma Grade.add (hf : Grade K ρ n a f) (hg : Grade K ρ n a g) : Grade K ρ n a (f+g) := by
  induction n generalizing f g with
  | zero => exact ⟨hf.1.add hg.1,hf.2.add hg.2⟩
  | succ _ ih =>
    exact ⟨ih hf.1 hg.1, fun α => (ih (hf.2 α) (hg.2 α)).congr
      (hf.ready.act_add hg.ready α).symm⟩

lemma Grade.mul (hf : Grade K ρ n a f) (hg : Grade K p n b g) : Grade K ρ n (a+b) (f*g) := by
  induction n generalizing f g with
  | zero => exact ⟨hf.1.mul hg.1,hf.2.mul hg.2⟩
  | succ _ ih =>
    exact ⟨ih hf.1 hg.1, fun α => ((ih (hf.2 α) hg.1).add (ih hf.1 (hg.2 α))).congr
      (hf.ready.act_mul hg.ready α).symm⟩

lemma zero_fast (K : Set (E N)) (ρ : Field N) (a : ℝ) : Fast K ρ a (0 : Batch ι N) := by
  intro n
  induction n with
  | zero =>
    refine ⟨Eventually.of_forall fun _ _ _ _ _ => contDiffAt_const,fun m => ⟨1,one_pos,?_⟩⟩
    filter_upwards [small] with h hh e x _
    have := hh.1
    simp only [Pi.zero_apply,abs_zero]
    positivity
  | succ n ih =>
    refine ⟨ih,fun α => ?_⟩
    rw [show act α (0 : Batch ι N) = 0 by
      rcases α with _|(_|i) <;> ext <;> simp [act,actD,NormalODE.df]]
    exact ih

lemma Grade.multiplier (hf : Grade K ρ n a f) (hu : Tier K ρ n b u) :
    Grade K ρ n (b+a) (lift u * f) := by
  induction n generalizing f u with
  | zero => exact ⟨(lift_ready hu.1).mul hf.1,hf.2.multiplier hu.2⟩
  | succ n ih =>
    refine ⟨ih hf.1 hu.1, fun α => Grade.congr ?_
      ((lift_ready hu.smooth).act_mul hf.ready α).symm⟩
    refine Grade.add ?_ (ih (hf.2 α) hu.1)
    cases α with
    | none =>
      rw [lift_time,zero_mul]
      exact zero_fast _ _ _ _
    | some o => exact ih hf.1 (hu.2 o)

lemma lift_stage (hu : Stage K 0 n a u) : Grade K 1 n a (lift u : Batch ι N) := by
  induction n generalizing u with
  | zero =>
    obtain ⟨C,hC,hb⟩ := hu.2
    refine ⟨lift_ready hu.1,fun m => ⟨C,hC,?_⟩⟩
    filter_upwards [hb] with h hb e x hx
    simpa only [lift,Pi.one_apply,abs_one,one_pow,mul_one] using hb x hx
  | succ n ih =>
    refine ⟨ih hu.1,fun α => ?_⟩
    cases α with
    | none =>
      rw [lift_time]
      exact zero_fast _ _ _ _
    | some o =>
      have hh := hu.2 o
      rw [show cost 0 o = 0 by cases o <;> rfl,sub_zero] at hh
      exact ih hh


end Corner.PulseBatch
