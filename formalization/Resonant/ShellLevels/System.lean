module
public import Resonant.RadialGap.Result

@[expose] public noncomputable section
namespace Corner.ShellLevels
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Harmonic ShellPolar
variable {w : E N} {m i j : ℕ} {F G : Field N}

open Shell Physical
variable {f g u V₀ W₀ : Line} {ψ Y : Field N} {μ ν : ℝ}
open ShellRadial
variable {φ η : Line} {j : ℕ}
open Angular RadialGround RadialGap
variable {δ : ℝ} {κ : Line → ℝ}

structure System (N : ℕ) (h : ℝ) (F : Field N) (V : Line) (δ : ℝ) where
  dimension : 3 ≤ N
  pos : 0 < h
  regular : ClassicalField (shell N) F
  pot : radialPotential F h V
  cont : ContinuousOn V band
  barrier : ∀ L ≥ 0, ∃ κ, Barrier N h L V δ κ
  val : ℕ → ℝ
  state : ℕ → Line
  ground : ∀ l, Ground N h (h^2*eigen N l) V (val l) (state l)

lemma systems (hN : 3 ≤ N) (hv : Calibrated v) (hu : Reference v (shell N) (sphere N) R) :
    ∃ δ > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ V : Line,
      radialPotential (R h) h V → ContinuousOn V band → Nonempty (System N h (R h) V δ) := by
  obtain ⟨δ,hδ,hb⟩ := uniform (by omega) hv hu
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hb,hu.1,self_mem_nhdsWithin] with h hb hr hh V hV hc
  have he : ClassicalField (shell N) (R h) := by
    refine ⟨fun x hx => ?_,hr.1⟩
    exact ((hr.2 x hx).comp (f := fun x => (h,x)) x
      (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp)
  obtain ⟨κ,hκ⟩ := hb V hV hc
  choose μ f hμ using exists_ground hN hh hV hc he
  exact ⟨hN,hh,he,hV,hc,fun L hL => ⟨κ,hκ L hL⟩,μ,f,hμ⟩

namespace System
variable (S : System N h F V₀ δ)

include S in
lemma dim : 2 ≤ N := by have := S.dimension; omega

lemma parameter_nonneg (l : ℕ) (hN : 2 ≤ N) (h : ℝ) :
    0 ≤ h^2 * eigen N l := by
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  exact mul_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
    (by linarith [Nat.cast_nonneg (α := ℝ) l]))

lemma separation (hl : l < k) :
    4/9 * (h^2*k) ≤ S.val k - S.val l :=
  (S.ground l).degree_gap (S.ground k) S.dim S.pos S.cont hl

lemma strict : StrictMono S.val := by
  intro i j hij
  have := S.pos
  have hj : 0 < j := by omega
  exact sub_pos.mp (lt_of_lt_of_le (by positivity) (S.separation hij))

lemma identify (hμ : μ < δ) (hf : UnitState N h (h^2 * eigen N l) V₀ μ f) :
    μ = S.val l := by
  have hg := S.ground l
  have ht := hg.minimal S.dim S.pos S.cont hf
  obtain ⟨κ,hb⟩ := S.barrier _ (parameter_nonneg l S.dim h)
  exact hb.unique S.dim S.pos S.cont hf hμ hg.toUnitState (ht.trans_lt hμ)

lemma level (hμ : μ < δ) (he : Level (shell N) h F μ) : ∃ l, μ = S.val l := by
  obtain ⟨ψ,hψ⟩ := he
  obtain ⟨l,i,a,_,ha⟩ := from_mode S.dimension S.pos S.pot S.cont hψ
  exact ⟨l,S.identify hμ ha⟩

end System


end Corner.ShellLevels
