module
public import Resonant.OrthogonalTube.Axes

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

def rate (M : Cylinder) (p : Slot) := speed M p.1 p.2.1
def radius (M : Cylinder) (p : Slot) := M.b p.1 p.2.1

def Regular (M : Cylinder) (X : Slot → E N) (p : Slot) :=
  Ortho M.toroidal (rate M p) (radius M p) (D R X p) (D T X p) (D P X p)

lemma smooth_rate (hm : Strip.Frame M) (hc : 0 < M.c p.1 p.2.1) :
    ContDiffAt ℝ ∞ (rate M) p :=
  (speed_regular (p := (p.1,p.2.1)) hm hc).comp p (f := pairOf)
    (contDiffAt_fst.prodMk contDiffAt_snd.fst)

lemma smooth_radius (hm : Strip.Frame M) : ContDiff ℝ ∞ (radius M) :=
  hm.bs.comp (f := pairOf) (contDiff_fst.prodMk contDiff_snd.fst)

lemma metric (hm : Strip.Frame M) (hc : 0 < M.c p.1 p.2.1) (hx : ContDiffAt ℝ ∞ X p)
    (he : ∀ᶠ q in 𝓝 p, Regular M X q) :
    Metric M.toroidal (rate M) (radius M) X p := by
  have ha := (smooth_rate hm hc).differentiableAt (by simp)
  have hb := (smooth_radius hm).differentiable (by simp) p
  exact ⟨hx,ha,hb,independent (a := speed M) ha,independent (a := M.b) hb,he⟩

theorem physical (h : Metric M.toroidal (rate M) (radius M) X p)
    (hf : ContDiffAt ℝ ∞ f (X p)) :
    geomLap M (cast (f ∘ X)) p = ↑(Lap f (X p)) := by
  have hfx := hf.comp p h.smooth
  rw [geomLap,dAng hfx]
  change (deriv (fun t => (vol M.toroidal (rate M) (radius M) (t,p.2):ℂ) *
      dz (slice (cast (f ∘ X)) p.2.2) t p.2.1) p.1 +
    deriv (fun t => (co M.toroidal (rate M) (radius M) (p.1,t,p.2.2):ℂ) *
      dx (slice (cast (f ∘ X)) p.2.2) p.1 t) p.2.1) /
      (vol M.toroidal (rate M) (radius M) p:ℂ) +
      ↑(D P (D P (f ∘ X)) p) / (radius M p:ℂ)^2 = _
  rw [dRad hfx h.dv,dTan hfx h.dc,← h.lap hf]
  push_cast
  rfl


end Corner.OrthogonalTube
