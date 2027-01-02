module
public import Resonant.Reading.Model

@[expose] public noncomputable section
namespace Corner.Reading
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside RefBuild Mobile Shore Sample NormalODE
variable {ι κ X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {x : X} {f : X → Y} {g : Y → Z} {a : ι → X} {F : ι → X → Y}
  {G : ι → Y → Z} {H : ι → X → Z} {w : ι → ℝ} {i j k n : ℕ} {C : ℝ}
open Gauge Lens OuterPath Weave FirstTrace Plumb Physical
variable {q : ι → ℝ} {U : ι → X → ℝ} {B : ι → X → ℝ} {V : ι → Y → ℝ}
variable {N : ℕ} {M : Setup N} {b : ι → Probe M} {L A : ℝ}
    {p : Probe M} {u : Piece N} {v : Normal} {P : Product M v}
    {y : E N} {s r t h : ℝ} {R : Set (E N)}
variable {z n₀ : E N} {D₀ : Set (E N)}
variable {m : ℤ} {l : ℕ} {fast : Bool}


open SectionPoint

lemma step_bound (M : Setup N) :
    Weighted SectionPoint.h SectionPoint.origin (step (M := M)) := by
  exact Weighted.scale (Tame.fixed (f := fun z : Input N => Real.exp z.2)
    contDiff_snd.exp (bounded M)) SectionPoint.pos

lemma step_pow (M : Setup N) (k : ℕ) :
    Weighted (fun p : SectionPoint M => p.h^k) SectionPoint.origin (fun p z => (p.step z)^k) := by
  refine (Weighted.scale (Tame.fixed (f := fun z : Input N => (Real.exp z.2)^k)
    (contDiff_snd.exp.pow _) (bounded M)) (w := fun p => p.h^k)
      fun p => pow_pos p.pos _).congr fun p => .of_forall fun z => ?_
  exact mul_pow _ _ _

lemma param_tame (M : Setup N) (fast : Bool) :
    Tame SectionPoint.origin (fun (p : SectionPoint M) z => p.param fast z / (1+|p.s|)) := by
  have ha : Tame SectionPoint.origin (fun (p : SectionPoint M) _ => p.s / (1+|p.s|)) :=
    bounded_const ⟨1,one_pos,fun p => by
      rw [Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : 0 < 1+|p.s|)]
      exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left zero_le_one)⟩
  have hb : Tame SectionPoint.origin (fun (p : SectionPoint M) _ => (1+|p.s|)⁻¹) :=
    bounded_const ⟨1,one_pos,fun p => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (abs_nonneg _))⟩
  cases fast
  · refine (ha.mul (Tame.fixed (f := fun z : Input N => Real.exp (-z.2))
      contDiff_snd.neg.exp (bounded M))).congr fun p => .of_forall fun z => ?_
    simp only [param,Bool.false_eq_true,↓reduceIte,SectionPoint.step,p.loc,Real.exp_neg,
      Pi.mul_apply]
    have := p.pos
    field_simp
  refine (ha.plus (hb.mul (Tame.fixed contDiff_fst.snd (bounded M)))).congr fun p =>
    .of_forall fun z => ?_
  simp [param,add_mul,div_eq_mul_inv,mul_comm]

lemma depth_tame (M : Setup N) (fast : Bool) :
    Tame SectionPoint.origin (fun p : SectionPoint M => p.depthAt fast) := by
  have hr : Tame SectionPoint.origin (fun (p : SectionPoint M) _ => p.q.r) := bounded_const (radius M)
  cases fast
  · exact hr
  have hh : Tame SectionPoint.origin (fun (p : SectionPoint M) _ => p.h) :=
    bounded_const ⟨1,one_pos,fun p => by rw [Real.norm_of_nonneg p.pos.le]; exact p.small⟩
  have hu := hr.plus (hh.mul (Tame.fixed contDiff_fst.snd (bounded M)))
  refine (hu.mul (Tame.fixed contDiff_snd.exp (bounded M))).congr fun p =>
    .of_forall fun z => ?_
  simp only [depthAt,param,SectionPoint.step,↓reduceIte,Pi.mul_apply,Pi.add_apply,p.loc]
  ring

lemma foot_tame (M : Setup N) :
    Tame SectionPoint.origin (footAt (M := M)) := by
  have hf := (foot_seen (P := M.P) (b := Marked.mark)
    (fun p => on_surface _ p.surface)).tame.reindex (SectionPoint.q (M := M))
  exact Tame.comp (F := fun _ z => z.1.1) (a := SectionPoint.origin) hf
    (Tame.fixed contDiff_fst.fst (bounded M))

lemma ray_tame (M : Setup N) (fast : Bool) :
    Tame SectionPoint.origin (fun p : SectionPoint M => p.rayAt fast) :=
  ((Tame.fixed contDiff_fst.fst.fst (bounded M)).pair (foot_tame M)).pair (depth_tame M fast)

lemma target_tame (M : Setup N) (fast : Bool) :
    Tame SectionPoint.origin (fun p : SectionPoint M => p.target fast) := by
  refine Tame.comp (F := fun p : SectionPoint M => p.rayAt fast) (a := SectionPoint.origin)
    (G := fun p => point p.c) ?_ (ray_tame M fast)
  simp_rw [ray_origin]
  exact (map_bound M.P).reindex SectionPoint.q


end Corner.Reading
