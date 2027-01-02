module
public import Resonant.SeedSeries.Base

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

def interaction (B : Built v (seed N k I χ) U) (D : Built v (0 : Field N) R) (j : ℕ) :=
  ∑ i ∈ Finset.range j,
    (delta B D (i+1)*D.W (j-i) + D.W (i+1)*delta B D (j-i) +
      delta B D (i+1)*delta B D (j-i))

lemma interaction_eq (B : Built v (seed N k I χ) U) (D : Built v (0 : Field N) R) (j : ℕ) :
    RefBuild.cross B.W j - RefBuild.cross D.W j = interaction B D j := by
  rw [RefBuild.cross,RefBuild.cross,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [delta]
  ring

lemma Setup.first (h : Setup B D O) (hN : 2 ≤ N) (hk : SeedOK v N k I χ) :
    EqOn (applyA v (delta B D 1)) (coeff (Lap (seed N k I χ))) O := by
  have h₀ := h.zero hN hk
  have he : EqOn (B.W 0) (D.W 0) O := fun _ hx => sub_eq_zero.mp (h₀ hx)
  have ht := mixed_agree h.isOpen h.signed h.signed (fun _ _ => rfl) he
  intro x hx
  rw [show applyA v (delta B D 1) x = _ from h.equation hN hk 0 hx]
  simp only [RefBuild.source,ite_true,RefBuild.cross,Finset.range_zero,Finset.sum_empty,
    sub_zero,zero_lap,show coeff (0 : Field N) = 0 by rfl,add_zero,
    Pi.sub_apply,Pi.add_apply,ht hx,add_sub_cancel_left]

def next (B : Built v (seed N k I χ) U) (D : Built v (0 : Field N) R) (j : ℕ) :=
  RefBuild.mixed rho (delta B D (j+1)) + RefBuild.slow (delta B D j) - interaction B D (j+1)

lemma Setup.step (h : Setup B D O) (hN : 2 ≤ N) (hk : SeedOK v N k I χ) (j : ℕ) :
    EqOn (applyA v (delta B D (j+2))) (next B D j) O := by
  intro x hx
  have hm := mixed_sub h.toPatch (w_reg B h.small (j+1)) (w_reg D h.base (j+1)) hx
  have hs := slow_sub (w_reg B h.small j) (w_reg D h.base j) hx
  rw [h.equation hN hk (j+1) hx,next,← interaction_eq]
  simp only [RefBuild.source,ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel,delta,
    Pi.add_apply,Pi.sub_apply,hm,hs]
  abel

end Corner.SeedSeries
