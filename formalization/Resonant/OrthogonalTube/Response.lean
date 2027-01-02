module
public import Resonant.OrthogonalTube.Physical

@[expose] public noncomputable section
namespace Corner.OrthogonalTube
open Set Filter Topology MeasureTheory JetPull
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {N n : ℕ} {x y z v w u : E N} {f : Field N} {M : Cylinder}
  {a b c h r t φ s g J : ℝ} {τ : Bool} {p q d e : Slot} {X : Slot → E N} 
  {A B C : Slot → ℝ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {F : Slot → Y}


open CylinderOp

def place (M : Cylinder) (X : Slot → E N) (h : ℝ) (p : Slot) := X (scalePoint M h p)

def miss (δ : Data N) (U : Family N) (M : Cylinder) (X : Slot → E N) (h : ℝ) (p : Slot) :=
  M.potential h p.1 p.2.1 - Z δ U h (place M X h p)

def correct (δ : Data N) (U : Family N) (β : Field N) (M : Cylinder) (X : Slot → E N)
    (h b : ℝ) (f : Field N) (p : Slot) :=
  let x := place M X h p
  Tphys δ U β h f x - b * f x + β x ^ 2 * miss δ U M X h p * f x

variable {δ : Data N} {U : Family N} {β : Field N} {G : CylinderOp.Space}

lemma corrected (hh : 0 < h)
    (hx : Metric M.toroidal (rate M) (radius M) X (scalePoint M h p))
    (hf : ContDiffAt ℝ ∞ f (place M X h p))
    (hw : β (place M X h p) = Strip.valB M h (pairOf p)) (U : Family N) (b : ℝ) :
    response M h b (cast (f ∘ X)) p = ↑(correct δ U β M X h b f p) := by
  rw [response,physical hx hf]
  change (Strip.valB M h (pairOf p):ℂ)^2 *
    ((M.potential h p.1 p.2.1:ℂ) * ↑(f (place M X h p)) -
      (h:ℂ)^2 * ↑(Lap f (place M X h p))) - (b:ℂ) * ↑(f (place M X h p)) = _
  unfold correct Tphys Corner.P Lin miss Z
  rw [← hw]
  push_cast
  have hne := Complex.ofReal_ne_zero.mpr hh.ne'
  field_simp
  ring

theorem identify (hm : ModelSmooth M) (hd : Strip.Valid M h) (S : Meridian.Scale)
    (hp : central h (pairOf p))
    (hx : Metric M.toroidal (rate M) (radius M) X (scalePoint M h p))
    (hf : ContDiffAt ℝ ∞ f (place M X h p))
    (hw : β (place M X h p) = Strip.valB M h (pairOf p))
    (he : G =ᶠ[𝓝 p] wrap M h (cast (f ∘ X))) (hg : rapidWave (slice G p.2.2))
    (δ : Data N) (U : Family N) (b : ℝ) :
    full S M h b G p =
      factor M h p.1 p.2.1 * ↑(correct δ U β M X h b f p) := by
  have hc : ContDiffAt ℝ ∞ (cast (f ∘ X)) (scalePoint M h p) :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp _ (hf.comp (f := X) (scalePoint M h p) hx.smooth)
  rw [conjugation hm hd S hp hc he hg,corrected (δ := δ) hd.hp hx hf hw U]


end Corner.OrthogonalTube
