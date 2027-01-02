module
public import Resonant.ShapeFrame.Pair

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

variable {b₀ : Strip.Bound S M h} {Q : Resolution (b₀.problem m)}

lemma Plane.outside (F : Plane b₀ Q v L n e d)
    (hk : ¬(k = ix n false ∨ k = ix n true)) (hu : Spans e d u) :
    ⟪Q.basis k,rep u⟫_ℂ = 0 := by
  obtain ⟨α,β,rfl⟩ := hu
  rw [← ((F.low.smul α).add (F.high.smul β)).val,inner_add_right,inner_smul_right,
    inner_smul_right,inner_smul_right,inner_smul_right,Q.basis.orthonormal.2 (not_or.mp hk).1,
    Q.basis.orthonormal.2 (not_or.mp hk).2]
  ring

lemma Plane.orthogonal (F : Plane b₀ Q v L n e d) (hu : PairFrame v M L h n m u)
    (hf : rapidWave f) (hk : k = ix n false ∨ k = ix n true) :
    ⟪Q.basis k,rep f⟫_ℂ =
      ⟪Q.basis k,bracket u f • rep u + bracket (star u) f • rep (star u)⟫_ℂ := by
  have E := travel hu
  have hp := E.project hf
  have hc : ⟪Q.basis k,rep (Quartic.project u (star u) f)⟫_ℂ = 0 := by
    rcases hk with rfl|rfl
    · exact orth_coord F.low hp.1 (hp.span E (Quartic.covering hu F.left))
    exact orth_coord F.high hp.1 (hp.span E (Quartic.covering hu F.right))
  have he : Meridian.Rep (rep f - (bracket u f • rep u + bracket (star u) f • rep (star u)))
      (Quartic.project u (star u) f) :=
    (read (Meridian.mem hf)).sub (((read (Meridian.mem E.fst)).smul _).add
      ((read (Meridian.mem E.snd)).smul _))
  rw [← he.val,inner_sub_right,sub_eq_zero] at hc
  exact hc

lemma Plane.project (F : Plane b₀ Q v L n e d) (hu : PairFrame v M L h n m u)
    (hf : rapidWave f) (H : Rim L h n m a r) (hn : n ≠ 0) (hr : 0 < r) (he : Marks Q L h m) :
    ContourJets.project (operator S M h m) a r (rep f) =
      bracket u f • rep u + bracket (star u) f • rep (star u) := by
  apply Q.basis.repr.injective
  apply lp.ext
  funext k
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply]
  change PairContour.pin Q k (PairContour.select (b₀.problem m).T a r (Meridian.lift S hf)) = _
  rw [PairContour.formula (H.off hn he) hr]
  by_cases hk : k = ix n false ∨ k = ix n true
  · rw [ite_eq_left ((H.is_pair hn he k).mpr hk)]
    exact F.orthogonal hu hf hk
  have ht := frame_in F.toSpace hu
  rw [ite_eq_right (mt (H.is_pair hn he k).mp hk),inner_add_right,inner_smul_right,
    inner_smul_right,F.outside hk ht,F.outside hk (F.closed ht),mul_zero,mul_zero,zero_add]

lemma project (H : Rim L h n m a r) (hn : n ≠ 0) (hr : 0 < r) (hs : S.L.potential = v.lower)
    (hd : Strip.Valid M h) (ho : ∀ k s, COrdered v M h m (modeIndex k s) (L h k m s))
    (hu : PairFrame v M L h n m u) (hf : rapidWave f) :
    ContourJets.project (operator S M h m) a r (rep f) =
      bracket u f • rep u + bracket (star u) f • rep (star u) := by
  let b := hd.bound S
  obtain ⟨R⟩ := resolve (b.problem m)
  have he := ShapePair.marks hs b R ho
  obtain ⟨e,d,E⟩ := plane H hn hs b R he
  exact E.project hu hf H hn hr he

end Corner.ShapeFrame
