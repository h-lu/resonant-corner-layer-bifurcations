module
public import Resonant.ShapeFrame.Seed

@[expose] public noncomputable section
namespace Corner.ShapeFrame
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip Quartic Compass
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {P : Problem S} {R : Resolution P}
  {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {k i j n m : ℕ} {a b c h s t C K r ε : ℝ} {σ τ : Bool}
  {u w f g e d ξ ζ : Wave} {α β γ μ : ℂ} {Y Z : Meridian.H}
open Passage (ix)
open ShapePair (Rim Marks)
variable {V : Revolution} {B : ShapeStrip.Block v V} {ρ δ A : ℝ}

/-- Gram data for a projected harmonic and its projected conjugate. -/
def measure (Y Z : Meridian.H) : ℝ × ℂ :=
  ((⟪Y,Y⟫_ℂ / (period:ℂ)).re, ⟪Z,Y⟫_ℂ / (period:ℂ))

def det (q : ℝ × ℂ) : ℝ := q.1^2 - Complex.normSq q.2
def gap (q : ℝ × ℂ) : ℝ := Real.sqrt (det q)
def lead (q : ℝ × ℂ) : ℝ := Real.sqrt ((q.1 + gap q) / 2)
def side (q : ℝ × ℂ) : ℂ := q.2 / (2 * lead q)
def recover (q : ℝ × ℂ) (Y Z : Meridian.H) : Meridian.H :=
  ((gap q : ℂ)⁻¹) • ((lead q : ℂ) • Y - side q • Z)

structure Coordinates (u : Wave) (Y Z : Meridian.H) (a : ℝ) (β : ℂ) : Prop where
  duo : Duo u (star u)
  main : Y = (a:ℂ) • rep u + β • rep (star u)
  other : Z = conj β • rep u + (a:ℂ) • rep (star u)
  large : ‖β‖ ≤ a

lemma coordinates (H : Rim L h n m a r) (hn : n ≠ 0) (hr : 0 < r)
    (hs : S.L.potential = v.lower) (hd : Strip.Valid M h)
    (ho : ∀ k s, COrdered v M h m (modeIndex k s) (L h k m s))
    (hu : PairFrame v M L h n m u) (hf : rapidWave f) (he : Oriented f u) :
    Coordinates u (ContourJets.project (operator S M h m) a r (rep f))
      (ContourJets.project (operator S M h m) a r (rep (star f)))
      ‖bracket f u‖ (bracket (star u) f) := by
  have hc : bracket u f = (‖bracket f u‖:ℂ) := by
    rw [← bracket_conj hf hu.1]
    exact (congrArg conj he.1).trans (Complex.conj_ofReal _)
  refine ⟨travel hu,?_,?_,?_⟩
  · rw [project H hn hr hs hd ho hu hf,hc]
  · have hh := Packets.bracket_star (star u) f
    rw [star_star] at hh
    rw [project H hn hr hs hd ho hu (star_rapid hf),hh,Packets.bracket_star,hc,
      Complex.conj_ofReal]
  rw [← bracket_conj hf (star_rapid hu.1),Complex.norm_conj]
  exact he.2

lemma Coordinates.gram (D : Coordinates u Y Z a β) :
    measure Y Z = (a^2 + ‖β‖^2,2 * a * β) := by
  have E := D.duo
  have h₀ := read (Meridian.mem E.fst)
  have h₁ := read (Meridian.mem E.snd)
  rw [D.main,D.other,measure]
  simp only [inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    h₀.scalar h₀,h₀.scalar h₁,h₁.scalar h₀,h₁.scalar h₁,E.left_norm,E.right_norm,E.orth,E.symm,
    mul_zero,zero_add,add_zero,mul_one,Complex.conj_ofReal,starRingEnd_self_apply]
  apply Prod.ext
  · have he : ((a:ℂ) * (a * (period:ℂ)) + β * (conj β * (period:ℂ))) / (period:ℂ) =
        ((a^2 + ‖β‖^2:ℝ):ℂ) := by
      rw [div_eq_iff period_ne]
      push_cast
      rw [← Complex.mul_conj']
      ring
    exact congrArg Complex.re he
  · dsimp
    rw [div_eq_iff period_ne]
    ring

lemma Coordinates.gap_eq (D : Coordinates u Y Z a β) :
    gap (measure Y Z) = a^2 - ‖β‖^2 := by
  have ha := (norm_nonneg β).trans D.large
  rw [gap,D.gram,det]
  simp only [Complex.normSq_eq_norm_sq,norm_mul,Complex.norm_ofNat,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg ha]
  rw [show (a^2 + ‖β‖^2)^2 - (2*a*‖β‖)^2 = (a^2 - ‖β‖^2)^2 by ring,
    Real.sqrt_sq (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) D.large _))]

lemma Coordinates.lead_eq (D : Coordinates u Y Z a β) :
    lead (measure Y Z) = a := by
  rw [lead,D.gap_eq,D.gram]
  dsimp
  rw [show (a^2 + ‖β‖^2 + (a^2 - ‖β‖^2))/2 = a^2 by ring,
    Real.sqrt_sq ((norm_nonneg β).trans D.large)]

lemma Coordinates.recover_eq (D : Coordinates u Y Z a β) (hg : 0 < gap (measure Y Z)) :
    recover (measure Y Z) Y Z = rep u := by
  have ha : 0 < a := by
    rw [D.gap_eq] at hg
    nlinarith [D.large,norm_nonneg β]
  have hb : side (measure Y Z) = β := by
    rw [side,D.lead_eq,D.gram]
    exact mul_div_cancel_left₀ β (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne'))
  have he : (a:ℂ) • Y - β • Z = (gap (measure Y Z):ℂ) • rep u := by
    rw [D.gap_eq,D.main,D.other]
    push_cast
    rw [← Complex.mul_conj']
    module
  rw [recover,D.lead_eq,hb,he,inv_smul_smul₀ (by exact_mod_cast hg.ne' : (gap (measure Y Z):ℂ) ≠ 0)]

end Corner.ShapeFrame
