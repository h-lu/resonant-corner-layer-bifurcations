module
public import Resonant.SeedSeries.Difference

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
variable {D : Built v (0 : Field N) R} {B : Built v (seed N k I χ) U}
  {H : Built v p U}

def prefactor (k : ℕ) (I : ℝ) := -1/(I*((k+1:ℕ):ℝ)*((k+2:ℕ):ℝ))

lemma normalize (k : ℕ) (I : ℝ) :
    ((k+2:ℕ):ℝ) * ((k+1:ℕ):ℝ) * prefactor k I = -1/I := by
  unfold prefactor
  by_cases hi : I = 0
  · simp [hi]
  field_simp

lemma Setup.seed_eq (h : Setup B D O) :
    EqOn (seed N k I χ) (fun x => prefactor k I * term (k+2) quadrupole x) O := by
  intro x hx
  have ht : χ (‖x‖-1) = 1 := h.cut x hx
  simp only [seed,ht,prefactor,term_val,rho]
  ring

lemma Setup.forcing (h : Setup B D O) (hN : 2 ≤ N) (hk : SeedOK v N k I χ) :
    EqOn (applyA v (delta B D 1))
      (tensor (Lap (term (k+2) quadrupole)) (fun _ => prefactor k I)) O := by
  have hs := term_smooth h.toPatch (Quad.basic h.toPatch).smooth (k+2)
  intro x hx
  have he := (h.isOpen.eventually_mem hx).mono (fun _ hy => h.seed_eq hy)
  rw [h.first hN hk hx]
  ext s
  rw [coeff,UC.lap_congr he,Zoom.lap_mul _ ((hs _ hx).of_le (by simp))]
  exact mul_comm _ _

lemma Setup.leading (h : Setup B D O) (hN : 2 ≤ N) (hk : SeedOK v N k I χ) :
    Tier O (k+1) (Quad O) (applyA v (delta B D 1) -
      tensor (term k quadrupole) (fun _ => -1/I)) := by
  have he := lap_high h.toPatch (h.quad (by omega)) (Quad.basic h.toPatch)
    (Admissible.const (prefactor k I)) k
  refine he.congr fun x hx => ?_
  rw [Pi.sub_apply,h.forcing hN hk hx,Pi.sub_apply]
  ext s
  simp only [Pi.sub_apply,tensor,Pi.smul_apply,smul_eq_mul,normalize]

lemma Setup.initial (h : Setup B D O) (hN : 2 ≤ N) (hk : SeedOK v N k I χ)
    (J : Retraction v) : Tier O k (Quad O) (delta B D 1) :=
  lift_actual J (h.admits 1) (h.forcing hN hk)
    (lap_order h.toPatch (h.quad (by omega)) (Quad.basic h.toPatch)
      (Admissible.const _) (k+2))

end Corner.SeedSeries
