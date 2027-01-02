module
public import Resonant.Homogeneous.Offset

@[expose] public noncomputable section
namespace Corner.Homogeneous
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Harmonic ShellPolar
variable {w : E N} {m i j : ℕ} {F G : Field N}

open Flatten Shell
variable {f u : Field N}
open Angular Module
variable {i₀ : Fin N} {σ : Fin N →₀ ℕ}

def Poly (N : ℕ) : Subalgebra ℝ C(E N,ℝ) :=
  Algebra.adjoin ℝ (range (fun i : Fin N =>
    (⟨coord i,(EuclideanSpace.proj i).continuous⟩ : C(E N,ℝ))))

lemma poly_separates (N : ℕ) : (Poly N).SeparatesPoints := by
  intro x y hxy
  obtain ⟨i,hi⟩ : ∃ i : Fin N, x i ≠ y i := by
    by_contra! he
    exact hxy (PiLp.ext he)
  exact ⟨coord i,⟨_,Algebra.subset_adjoin (mem_range_self i),rfl⟩,hi⟩

def Misses (f : Field N) : Prop := ∀ l, ∀ p ∈ space N l, br p f = 0

lemma misses (hN : 3 ≤ N) (hf : Continuous f) (ho : ∀ l p, Solid l p → br p f = 0) :
    Misses f := by
  intro l
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    intro p hp
    rw [split hN] at hp
    obtain ⟨u,hu,q,hq,rfl⟩ := Submodule.mem_sup.mp hp
    rw [br_add (by omega) (mem_harmonics.mp hu).reg.continuous
      (continuous (low_le N l hq)) hf,ho l u hu,zero_add]
    match l with
    | 0 | 1 => rw [show q = 0 from hq,br_zero]
    | l+2 =>
      obtain ⟨z,hz,rfl⟩ := hq
      rw [mul_rad_br]
      exact ih l (by omega) z hz

lemma gen_mul (ho : Misses f) (i : Fin N) : Misses (coord i * f) := by
  intro l p hp
  rw [br,← mul_assoc,mul_comm p]
  exact ho (l+1) _ (coord_mul hp i)

lemma poly_mul (hN : 3 ≤ N) {g : C(E N,ℝ)} (hg : g ∈ Poly N) :
    ∀ f : Field N, Continuous f → Misses f → Misses ((g : E N → ℝ) * f) := by
  induction hg using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact fun _ _ h => gen_mul h i
  | algebraMap a =>
    intro f _ ho l p hp
    change br p (a • f) = 0
    rw [br_smul',ho l p hp,mul_zero]
  | add u v _ _ hu hv =>
    intro f hf ho l p hp
    change br p (((u:E N → ℝ) + (v : E N → ℝ)) * f) = 0
    rw [add_mul,br_comm,br_add (by omega) (u.continuous.mul hf) (v.continuous.mul hf) (continuous hp),
      br_comm,br_comm _ p,hu f hf ho l p hp,hv f hf ho l p hp,add_zero]
  | mul u v _ _ hu hv =>
    intro f hf ho
    change Misses (((u:E N → ℝ) * (v : E N → ℝ)) * f)
    rw [mul_assoc]
    exact hu _ (v.continuous.mul hf) (hv f hf ho)

lemma poly_orth (hN : 3 ≤ N) (hf : Continuous f) (ho : Misses f)
    {g : C(E N,ℝ)} (hg : g ∈ Poly N) : br g f = 0 := by
  have h := poly_mul hN hg f hf ho 0 1 one_mem
  rwa [br,one_mul] at h


end Corner.Homogeneous
