module
public import Resonant.SpinZero.High
public import Resonant.PairCubic.Lower
public import Resonant.Curve.Turn

@[expose] public noncomputable section
namespace Corner.SpinDegree
open Set Filter Topology MeasureTheory Meridian
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 460000
open Away (Regime)
open CubicDecay
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {h t a b c ε C K T δ : ℝ} {n m j : ℕ} {σ : Bool}
  {ι : Type} {R : Regime ι} {N : ι → ℕ}
open BandRank (box)
open BlockDegree (Narrow Ready Enough)
open CenterRank (single)
variable {J : ι → ℕ}
open PairCubic PairAxes
variable {D : PairAxes.Two} {z : E 4} {x y : E 2} {B : ℝ} {A : Set ℝ}
  {α β : ℂ} {e : Fin 4 → Packet 1}

def bend (t a : ℝ) (x : E 2) :=
  ((1-t)*a+t) • x + (t*(1-t)) • Curve.turn x

lemma bend_zero (ht : t ∈ Ioo (0:ℝ) 1) (ha : bend t a x = 0) : x = 0 := by
  have hh := congrArg (fun y => ⟪y,Curve.turn x⟫_ℝ) ha
  simp only [bend,inner_add_left,real_inner_smul_left,Curve.orthogonal,
    real_inner_self_eq_norm_sq,Curve.isometry,inner_zero_left,mul_zero,zero_add] at hh
  by_contra hn
  exact (mul_pos (mul_pos ht.1 (sub_pos.mpr ht.2))
    (sq_pos_of_pos (norm_pos_iff.mpr hn))).ne' hh

def path (D : PairAxes.Two) (B C t : ℝ) (z : E 4) :=
  D.join (bend t (amp B C (D.fst z) (D.snd z)) (D.fst z))
    (bend t (amp B C (D.snd z) (D.fst z)) (D.snd z))

lemma continuous (D : PairAxes.Two) (B C : ℝ) : Continuous (Function.uncurry (path D B C)) := by
  unfold Function.uncurry path Axes.join bend amp
  fun_prop

lemma start (D : PairAxes.Two) (B C : ℝ) (z : E 4) :
    path D B C 0 z = gradient (energy D B C) z := by
  simp [gradient_eq,path,bend,field]

lemma finish (D : PairAxes.Two) (B C : ℝ) (z : E 4) : path D B C 1 z = z := by
  simp [path,bend]

lemma avoids (ha : 0 < a) (hb : a ≤ B) (hc : a ≤ |B+C|) (hz : z ≠ 0)
    (ht : t ∈ Icc (0:ℝ) 1) : path D B C t z ≠ 0 := by
  rcases ht.1.eq_or_lt with e|hp
  · rw [← e,start,gradient_eq]
    exact norm_pos_iff.mp ((mul_pos (by positivity : 0 < a/4)
      (pow_pos (norm_pos_iff.mpr hz) 3)).trans_le (lower D ha hb hc z))
  rcases ht.2.eq_or_lt with e|hq
  · rw [e,finish]; exact hz
  intro h
  apply hz
  apply D.ext
  · simpa only [map_zero] using bend_zero (a := amp B C (D.fst z) (D.snd z))
      (x := D.fst z) ⟨hp,hq⟩ (by simpa [path] using congrArg D.fst h)
  simpa only [map_zero] using bend_zero (a := amp B C (D.snd z) (D.fst z))
    (x := D.snd z) ⟨hp,hq⟩ (by simpa [path] using congrArg D.snd h)

lemma alive (D : PairAxes.Two) (hh : 0 < h) (hb : 4*h^(9:ℝ) ≤ B)
    (hc : 4*h^(9:ℝ) ≤ |B+C|) : BlockDegree.Alive (energy D B C) (h^(9:ℝ)) := by
  have ha : 0 < 4*h^(9:ℝ) := by positivity
  refine ⟨⟨smooth D B C,?_⟩,⟨path D B C,continuous _ _ _, fun z =>
    ⟨start _ _ _ _,finish _ _ _ _,fun hz _ ht => avoids ha hb hc hz ht⟩⟩,?_⟩
  · intro s x
    simp only [energy,map_smul,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    ring
  intro z hz
  rw [gradient_eq]
  convert lower D ha hb hc z using 1
  rw [hz]
  ring

end Corner.SpinDegree
