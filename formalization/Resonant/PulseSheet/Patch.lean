module
public import Resonant.PulseRoot.Result

@[expose] public noncomputable section
namespace Corner.PulseSheet
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
open Directional Corner.Germ Corner.Separation
variable {ι : Type} {R : Regime ι} {n k i j : ℕ}
  {N : ℕ} {B : Base N} {d : Data N} {U : Family N} {χ : RealChart N} {f : ι → RealPath N}
  {H t h K T β p L A₀ δ c ε b y x Y P W : ℝ}
open Turning
variable {A : Base N} {ξ : ℝ → Line} {σ : ScalarChart N} {z : E N} {r a u : ℝ}

def graph (U : Family N) (χ : RealChart N) (H : ℝ) (z : ℝ × ℝ) :=
  lift U (timeH H z.1) (χ.w z.1 z.2)

def sheet (U : Family N) (χ : RealChart N) (H : ℝ) (ξ : ℝ → Line) (t y : ℝ) :=
  graph U χ H (t,ξ t y)

structure Patch (A : Base N) (U : Family N) (χ : RealChart N)
    (H L T p β : ℝ) (ξ : ℝ → Line) : Prop where
  slice : ∀ t, |t| ≤ H^p → Slice A A.d U χ H L T t
  root : ∀ t, |t| ≤ H^p → ∀ y : ℝ, y^2 = -χ.m t → |y| < H^β
  inverse : ∀ t, |t| ≤ H^p → ∀ y, |y| ≤ H^β →
    |ξ t y| < H^T ∧ χ.Y t (ξ t y) = y ∧ ContDiffAt ℝ ∞ (Function.uncurry ξ) (t,y)
  left : ∀ t, |t| ≤ H^p → ∀ x, |x| ≤ H^T → ξ t (χ.Y t x) = x

lemma ready (h : ∀ t ∈ timeBox H p, Ready B A.d U χ H L T δ β c t) :
    Patch A U χ H L T p β (PulseRoot.back B A.d U χ H δ) := by
  refine ⟨fun t ht => ?_,fun t ht _ hy => PulseRoot.inside (h t (abs_le.mp ht)) hy,
    fun t ht y hy => ?_,fun t ht => (h t (abs_le.mp ht)).complete.left⟩
  · have s := (h t (abs_le.mp ht)).slice
    exact ⟨rfl,s.hp,s.hq,s.pos,s.neu,s.reg,s.frame,s.center,s.gap,s.smooth,s.minimum⟩
  have s := h t (abs_le.mp ht)
  obtain ⟨hx,he⟩ := PulseRoot.preimage s hy
  refine ⟨hx,he,?_⟩
  exact ScalarModel.back_reg (p := parD B A.d U χ H δ ∘ Prod.fst)
    (s := spanD B χ δ ∘ Prod.fst) (q := Prod.snd) (a := δ^5)
    (s.inside.line _ hy).real.inv (s.par.comp (t,y) contDiffAt_fst)
    (s.span.comp (t,y) contDiffAt_fst) s.inside.vertical contDiffAt_snd

lemma smooth (s : Slice A A.d U χ H L T t) (hx : |x| ≤ H^T) (hz : z ∈ A.d.closed) :
    ContDiffAt ℝ ∞ (Function.uncurry (graph U χ H)) ((t,x),z) := by
  have hh : ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × E N => timeH H p.1.1) ((t,x),z) :=
    (time_smooth _).contDiffAt.comp _ contDiffAt_fst.fst
  have hu := (s.reg z hz).comp
    (f := fun p : (ℝ × ℝ) × E N => (timeH H p.1.1,p.2)) ((t,x),z) (hh.prodMk contDiffAt_snd)
  have hv := (s.frame.2.1 z hz).comp
    (f := fun p : (ℝ × ℝ) × E N => (p.1.1,p.2)) ((t,x),z)
    (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have hw := ((s.graph hx).2.2.2.2.2.2.1 z hz).1
  exact hu.add (hh.mul ((contDiffAt_fst.snd.mul hv).add hw))

lemma amplitude (s : Slice A A.d U χ H L T t) (hx : |x| ≤ H^T) :
    pair A (vecD A χ t) (waveD A χ t x) = x := by
  have h := s.orth hx
  rw [show pair s.physical = pair A from pair_alter s.mean,
    map_sub,map_smul,smul_eq_mul,s.line_at.unit,mul_one] at h
  exact sub_eq_zero.mp h


end Corner.PulseSheet
