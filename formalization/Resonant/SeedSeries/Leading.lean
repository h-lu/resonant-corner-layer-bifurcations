module
public import Resonant.SeedSeries.Identity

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

def rhs (m : ℕ) (f g : Line) :=
  (2*((m+1:ℕ):ℝ)) • deriv g + (((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)) • f

lemma Setup.start (h : Setup B D O) (hN : 3 ≤ N) (hk : SeedOK v N k I χ) :
    Front O k (applyA v (delta B D 1)) (fun _ => -1/I) :=
  ⟨Admissible.const _,Tier.erase (h.leading (by omega) hk) (h.quad (by omega))⟩

lemma Setup.recur (h : Setup B D O) (hN : 3 ≤ N) (hv : Calibrated v)
    (hk : SeedOK v N k I χ) (he : m+j+1 = k)
    (hf : Front O (m+2) (delta B D j) f) (hg : Front O (m+1) (delta B D (j+1)) g) :
    Front O m (applyA v (delta B D (j+2))) (rhs m f g) := by
  have hz := h.high (by omega) hv hk (j+1)
  have ht := Tier.drop hz h.toPatch h.free (by omega : m+1 ≤ k+1-(j+1))
  have hu := ((hg.mixed h.toPatch).add (hf.slow h.toPatch)).sub_high ht
  exact hu.congr (h.step (by omega) hk j)

lemma Setup.front_exists (h : Setup B D O) (hN : 3 ≤ N) (hv : Calibrated v)
    (hk : SeedOK v N k I χ) (i : ℕ) (hi : i ≤ k+1) :
    ∃ f, Front O (k+1-i) (delta B D i) f := by
  obtain ⟨J⟩ := retract hv
  have hn : 2 ≤ N := by omega
  have hl := lower_reg hn D
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    match i with
    | 0 =>
      refine ⟨0,Admissible.const 0,Span.zero.congr fun x hx => ?_⟩
      rw [Pi.sub_apply,h.zero hn hk hx,head,tensor,smul_zero,sub_zero]
    | 1 => exact ⟨_,((h.start hN hk).invert J h.toPatch hl hN (h.admits _)).1⟩
    | j+2 =>
      let m := k+1-(j+2)
      obtain ⟨f,hf⟩ := ih j (by omega) (by omega)
      obtain ⟨g,hg⟩ := ih (j+1) (by omega) (by omega)
      rw [show k+1-j = m+2 by omega] at hf
      rw [show k+1-(j+1) = m+1 by omega] at hg
      have he := h.recur hN hv hk (show m+j+1 = k by omega) hf hg
      exact ⟨_,(he.invert J h.toPatch hl hN (h.admits _)).1⟩

structure Sequence (v : Normal) (k : ℕ) (I : ℝ) (F : ℕ → Line) : Prop where
  regular : ∀ i ≤ k+1, Admissible (F i)
  zero : F 0 = 0
  start : A v.lower (F 1) = fun _ => -1/I
  step : ∀ j m : ℕ, m+j+1 = k → A v.lower (F (j+2)) = rhs m (F j) (F (j+1))

lemma Setup.sequence (h : Setup B D O) (hN : 3 ≤ N) (hv : Calibrated v)
    (hk : SeedOK v N k I χ) :
    ∃ F : ℕ → Line, Sequence v k I F ∧ ∀ i ≤ k+1, Front O (k+1-i) (delta B D i) (F i) := by
  choose! F hF using h.front_exists hN hv hk
  have hn : 2 ≤ N := by omega
  have hl := lower_reg hn D
  refine ⟨F,⟨fun i hi => (hF i hi).good,?_,?_,?_⟩,hF⟩
  · have he : Front O (k+1-0) (delta B D 0) 0 := by
      refine ⟨Admissible.const 0,Span.zero.congr fun x hx => ?_⟩
      rw [Pi.sub_apply,h.zero hn hk hx,head,tensor,smul_zero,sub_zero]
    exact (hF 0 (by omega)).unique he h.toPatch hN
  · exact ((hF 1 (by omega)).image h.toPatch hl).unique (h.start hN hk) h.toPatch hN
  intro j m he
  have h₁ := hF j (by omega)
  have h₂ := hF (j+1) (by omega)
  have h₃ := hF (j+2) (by omega)
  rw [show k+1-j = m+2 by omega] at h₁
  rw [show k+1-(j+1) = m+1 by omega] at h₂
  rw [show k+1-(j+2) = m by omega] at h₃
  exact (h₃.image h.toPatch hl).unique (h.recur hN hv hk he h₁ h₂) h.toPatch hN

end Corner.SeedSeries
