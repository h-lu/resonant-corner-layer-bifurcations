module
public import Resonant.Gauge.Path

@[expose] public noncomputable section
namespace Corner.Gauge
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside RefBuild Mobile Shore Sample NormalODE
variable {ι κ X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {x : X} {f : X → Y} {g : Y → Z} {a : ι → X} {F : ι → X → Y}
  {G : ι → Y → Z} {H : ι → X → Z} {w : ι → ℝ} {i j k n : ℕ} {C D : ℝ}
variable {m l : ℤ} {W H : ι → X → Line} {V : X → Line} {O K : Set X} {s t : ℝ}
open Whorl
variable {N : ℕ} {P : Pool N} {v : Normal} {R : Whorl.Branches P v}
  {b : ι → Spot P} {D : ι → Set (E N)} {c : Sample.Path N}
  {x y : E N} {S : Set (E N)} {r : ℝ}


def shift (R : Whorl.Branches P v) (c : Sample.Path N) (S : Set (E N)) (j : ℕ)
    (z : Ray N) :=
  moving (c.run z.1.1).tube (R.layer (c.run z.1.1) S) j (z.1.2,z.2)

def rest (R : Whorl.Branches P v) (c : Sample.Path N) (S : Set (E N)) (j : ℕ)
    (z : Ray N) :=
  carry (c.run z.1.1).tube (R.layer (c.run z.1.1) S) j (z.1.2,z.2)

lemma partial_slice {F : Ray N → Line} {z : Ray N} (h : regular F z) (s : ℝ) :
    pd (fun y : E N × ℝ => F ((z.1.1,y.1),y.2)) (0,1) (z.1.2,z.2) s =
      pd F (0,1) z s := by
  let M : E N × ℝ →L[ℝ] Ray N := ((0 : E N × ℝ →L[ℝ] ℝ).prod
    (ContinuousLinearMap.fst ℝ (E N) ℝ)).prod (ContinuousLinearMap.snd ℝ (E N) ℝ)
  have hh : HasFDerivAt (fun y : E N × ℝ => ((z.1.1,y.1),y.2)) M (z.1.2,z.2) :=
    ((hasFDerivAt_const _ _).prodMk hasFDerivAt_fst).prodMk hasFDerivAt_snd
  exact DFunLike.congr_fun ((((h.reg.at_s rfl s).differentiableAt
    (by simp)).hasFDerivAt.comp _ hh).fderiv) (0,1)

lemma rest_eq (h : Reg (zone c) (shift R c S j)) :
    EqOn (rest R c S j) (time _ * peel (shift R c S j)) (zone c) := by
  intro z hz
  ext s
  refine congrArg (s * ·) (integral_congr_ae (.of_forall fun t => ?_))
  have hu : compress (z,t.val) ∈ zone c := zone_star c ⟨hz,t.2⟩
  exact congrArg ((1:ℝ) • ·) (partial_slice (F := shift R c S j)
    (z := compress (z,t.val)) (h _ hu) s)

lemma shift_reg (R : Whorl.Branches P v) (hS : Label c.base.d S) (j : ℕ) :
    Reg (zone c) (shift R c S j) := by
  induction j with
  | zero => exact chartLayer_reg R hS 0
  | succ j ih =>
    have hr : Reg (zone c) (rest R c S j) :=
      (Reg.mul (F := time _) (fun _ _ _ => contDiffAt_snd)
        (peel_reg ih (zone_open c) (zone_star c))).congr (zone_open c) (rest_eq ih)
    exact (chartLayer_reg R hS (j+1)).add hr

lemma rest_reg (R : Whorl.Branches P v) (hS : Label c.base.d S) (j : ℕ) :
    Reg (zone c) (rest R c S j) :=
  (Reg.mul (F := time _) (fun _ _ _ => contDiffAt_snd)
    (peel_reg (shift_reg R hS j) (zone_open c) (zone_star c))).congr
    (zone_open c) (rest_eq (shift_reg R hS j))

def coeff (R : Whorl.Branches P v) (S : Set (E N)) (j : ℕ) : Profile N :=
  fun a => R.center a S j

lemma coeff_reg (R : Whorl.Branches P v) (hS : Label c.base.d S) (j : ℕ) :
    Reg (univ ×ˢ region c.base.tube) (along (coeff R S j) c) := by
  refine pull_reg (A := fun z => (z,0)) (shift_reg R hS j)
    (fun _ _ => contDiffAt_id.prodMk contDiffAt_const) ?_
  exact fun z hz => ⟨hz.2,by
    change |(0:ℝ)| < c.base.tube.R
    rw [abs_zero]; exact c.base.tube.pos c.base.valid⟩


end Corner.Gauge
