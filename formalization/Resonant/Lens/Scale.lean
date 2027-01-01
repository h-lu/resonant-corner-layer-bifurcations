module
public import Resonant.Lens.Algebra

@[expose] public noncomputable section
namespace Corner.Lens
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside RefBuild Mobile Shore Sample NormalODE
variable {N : ℕ} {d e : Data N} {x y : E N} {s t r : ℝ} {i j k m : ℕ}
    {p q g : Field N} {ι κ X Y Z : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
open Gauge OuterPath
variable {M : Setup N} {L L' A B : ℝ} {v : Normal} {R : Whorl.Branches M.P v}
variable {b : ι → Probe M} {p₀ : Probe M} {f g u w : Piece N}


lemma bounded_const {a : ι → X} {y : ι → Y} (hy : ∃ C > 0, ∀ i, ‖y i‖ ≤ C) :
    Tame a (fun i _ => y i) := by
  refine ⟨fun _ => contDiffAt_const,fun k => ?_⟩
  by_cases hk : k = 0
  · subst k
    simpa only [norm_iteratedFDeriv_zero] using hy
  simp only [iteratedFDeriv_const_of_ne hk,Pi.zero_apply,norm_zero]
  exact ⟨1,one_pos,fun _ => zero_le_one⟩

lemma at_zero [FiniteDimensional ℝ X] {G : X → Y} (hg : ContDiff ℝ ∞ G) :
    Tame (fun _ : ι => (0:X)) (fun _ => G) :=
  Tame.fixed hg ⟨1,one_pos,fun _ => by simp⟩

lemma tame_weight (b : ι → Probe M) (hL : 0 ≤ L) :
    Tame (fun _ : ι => (0:X)) (fun i _ => (b i).h^L) :=
  bounded_const ⟨1,one_pos,fun i => by
    rw [Real.norm_of_nonneg ((b i).pow _).le]; exact (b i).shrink hL⟩

lemma space_tame (b : ι → Probe M) (hL : 0 ≤ L) :
    Tame (fun _ : ι => (0:Box N)) (fun i z => (b i).h^L • z.2.2) :=
  ((tame_weight (X := Box N) b hL).pair (at_zero contDiff_snd.snd)).post
    (g := fun z : ℝ × E N => z.1 • z.2) (contDiff_fst.smul contDiff_snd)

lemma motion_tame (b : ι → Probe M) (hL : 0 ≤ L) :
    Tame (fun _ : ι => (0:Box N)) (fun i => (b i).motion L) := by
  have hh : Tame (fun _ : ι => (0:Box N)) (fun i _ => (b i).spot.point) :=
    bounded_const ((spots M.P).value.imp fun _ h => ⟨h.1,fun i => h.2 (b i).spot⟩)
  exact hh.plus ((at_zero contDiff_snd.fst).pair (space_tame b hL))

lemma Cost.loss (h : Cost b L A f) (hl : L ≤ L') : Cost b L' A f := by
  let G := fun i (z : Box N) => (z.1,z.2.1,(b i).h^(L'-L) • z.2.2)
  have hg : Tame (fun _ : ι => (0:Box N)) G :=
    (at_zero contDiff_fst).pair ((at_zero contDiff_snd.fst).pair
      (space_tame b (sub_nonneg.mpr hl)))
  have hz : Weighted (fun i => (b i).h^A) (fun i => G i 0) (fun i => (b i).view L f) := by
    simpa only [Cost,G,Prod.fst_zero,Prod.snd_zero,smul_zero,Prod.mk_zero_zero] using h
  refine (hz.comp (F := G) hg).congr fun i => .of_forall fun z => ?_
  simp [Probe.view,Probe.move,Probe.motion,G,smul_smul,← Real.rpow_add (b i).pos]

lemma Cost.slow {F : Slow N ℝ} (h : Seen (fun i => (b i).spot) F) (hL : 0 ≤ L) :
    Cost b L 0 (fixedField F) := by
  refine plain (Tame.comp (F := fun i => (b i).motion L) (a := fun _ => (0:Box N))
    (G := fun i => along F (b i).c) ?_ (motion_tame b hL))
  simpa only [Probe.motion_zero] using h.tame

lemma Cost.power (b : ι → Probe M) (L A : ℝ) : Cost b L A (realPower A) := by
  have h := at_zero (ι := ι) (G := fun z : Box N => Real.exp (z.1*A))
    ((contDiff_fst.mul contDiff_const).exp)
  refine (Weighted.scale h (fun i => (b i).pow A)).congr fun i => .of_forall fun z => ?_
  change ((b i).h*Real.exp z.1)^A = (b i).h^A * Real.exp (z.1*A)
  rw [Real.mul_rpow (b i).pos.le (Real.exp_pos _).le,
    Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]

lemma Cost.nat (b : ι → Probe M) (L : ℝ) (k : ℕ) : Cost b L k (fixedPow k) := by
  rw [show fixedPow (N := N) k = realPower (k:ℝ) by ext; simp [fixedPow,realPower]]
  exact power b L _

lemma Cost.step (b : ι → Probe M) (L : ℝ) : Cost b L 1 (fun _ _ h _ => h) := by
  refine (power b L 1).congr fun i => .of_forall fun z => ?_
  simp [Probe.read,realPower]

end Corner.Lens
