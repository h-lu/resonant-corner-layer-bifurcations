module
public import Resonant.Plumb.Deficit

@[expose] public noncomputable section
namespace Corner.Plumb
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside RefBuild Mobile Shore Sample NormalODE
variable {ι κ X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {x : X} {f : X → Y} {g : Y → Z} {a : ι → X} {F : ι → X → Y}
  {G : ι → Y → Z} {H : ι → X → Z} {w : ι → ℝ} {i j k n : ℕ} {C D : ℝ}
open Gauge Lens OuterPath Weave FirstTrace
variable {q : ι → ℝ} {U : ι → X → ℝ} {B : ι → X → ℝ} {V : ι → Y → ℝ}
variable {N : ℕ} {M : Setup N} {b : ι → Probe M} {L A : ℝ}
    {p : Probe M} {u : Piece N} {v : Normal} {P : Product M v}
    {d : Data N} {y : E N} {s r t h : ℝ} {c : Sample.Path N} {R : Set (E N)}
variable {φ ψ : Line} {T : Refs N} {σ : ℝ}


def centered (u : Piece N) := u - fixedField base

lemma eval_zero (p : Probe M) (u : Piece N) : lineAt p (logPiece 0 u) = lineAt p u := by
  ext
  simp [lineAt,logPiece,logs_zero]

lemma standard (p : Probe M) (u : Piece N) :
    lineAt p (potentialOf u) =
      (fun _ => 2*(|p.d.q p.x| / p.h)) + (fun t => 2/p.h * lineAt p (centered u) t) := by
  funext t
  let a := p.c.run (p.t+t)
  change 2 * (u a p.D p.h p.x - a.d.p p.x) / p.h =
    2*(|a.d.q p.x| / p.h) + 2/p.h*(u a p.D p.h p.x - a.d.m p.x)
  rw [Data.m]
  ring

lemma log_rule (p : Probe M) (hu : Cost (id : Probe M → Probe M) expo 0 u) :
    lineAt p (logPiece 1 (potentialOf u)) =ᶠ[𝓝 0]
      (fun t => 2/p.h * lineAt p (logPiece 1 (centered u)) t) - lineAt p (potentialOf u) := by
  have ht : Tendsto (fun t : ℝ => (p.h,p.t+t,p.x)) (𝓝 0) (𝓝 p.loc) := by
    simpa [Probe.loc,Spot.point,Probe.x,Probe.t] using
      (show ContinuousAt (fun t : ℝ => (p.h,p.t+t,p.x)) 0 by fun_prop).tendsto
  filter_upwards [ht.eventually (((hu.smooth p).of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually
    (by simp))] with t hs
  let a := p.c.run (p.t+t)
  have hd : DifferentiableAt ℝ (fun h => u a p.D h p.x) p.h :=
    (hs.differentiableAt (by simp)).comp p.h (f := fun h => (h,p.t+t,p.x))
      (differentiableAt_id.prodMk (differentiableAt_const _))
  change logD 1 (fun h => Corner.Z a.d (u a p.D) h p.x) p.h =
    2/p.h * logs 1 (u a p.D-fixed a.d.m) p.h p.x - Corner.Z a.d (u a p.D) p.h p.x
  rw [log_Z (f := u a p.D) a.d p.pos hd]
  ring

lemma div_scale (p : Probe M) (hf : Simple φ (C*p.h^(1:ℝ))) :
    Simple (fun t => 2/p.h * φ t) (2*C) := by
  have he := hf.scalar (2/p.h)
  rw [Real.rpow_one,abs_of_pos (div_pos two_pos p.pos),
    show 2/p.h*(C*p.h) = 2*C by have := p.pos; field_simp] at he
  exact he

lemma both_logs (P : Product M v) (hv : Calibrated v) :
    ∃ C > 0, ∀ p : Probe M,
      1 * weight p.d p.h p.x - C ≤ Corner.Z p.a.d (P.f p.a p.D) p.h p.x ∧
      ∀ k ≤ 1, Simple (lineAt p (logPiece k (potentialOf P.f))) (C*weight p.d p.h p.x) := by
  obtain ⟨A,hA,ha⟩ := deviation P hv (id : Probe M → Probe M) 0
  obtain ⟨B,hB,hb⟩ := deviation P hv (id : Probe M → Probe M) 1
  refine ⟨4+2*A+2*B,by positivity,fun p => ?_⟩
  have ht := ha p
  rw [eval_zero] at ht
  have h₁ := div_scale p ht
  have h₂ := div_scale p (hb p)
  let r := |p.d.q p.x| / p.h
  have hr : 0 ≤ r := div_nonneg (abs_nonneg _) p.pos.le
  have hz : Simple (lineAt p (potentialOf P.f)) (2*r + 2*A) := by
    rw [standard]
    have hu := (Simple.const (2*r)).add h₁
    rwa [abs_of_nonneg (by positivity : 0 ≤ 2*r)] at hu
  have hx : Corner.Z p.a.d (P.f p.a p.D) p.h p.x =
      2*r + 2/p.h * lineAt p (centered P.f) 0 := by
    have he := congrFun (standard p P.f) 0
    simp only [Pi.add_apply,lineAt,add_zero] at he ⊢
    exact he
  change 1*(1+r) - _ ≤ _ ∧ ∀ k ≤ 1, Simple _ (_*(1+r))
  constructor
  · rw [hx]
    have h : -(2*A) ≤ 2/p.h * lineAt p (centered P.f) 0 := (abs_le.mp h₁.val).1
    linarith
  intro k hk
  have h₃ : 2*B + (2*r + 2*A) ≤ (4+2*A+2*B)*(1+r) := by
    nlinarith [mul_nonneg hA.le hr,mul_nonneg hB.le hr]
  rcases (by omega : k = 0 ∨ k = 1) with rfl|rfl
  · rw [eval_zero]; exact hz.mono (by linarith)
  exact ((h₂.sub hz).congr (log_rule p P.bound)).mono h₃

end Corner.Plumb
