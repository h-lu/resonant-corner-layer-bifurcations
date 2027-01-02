module
public import Resonant.ShapeTransport.Scale

@[expose] public noncomputable section
namespace Corner.ShapeTransport
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open ShapeODE (Plane Sector)
open ShapeBox (Hub)
open ShapeAmp (Terms Amp)
open ShapeOrbit (observe)
open ShapeRead (Estimate)
variable {K I : Set ℝ} {U : Terms} {A : Plane → Wave} {p q y : Plane}
  {a b h t x z r s c C ρ ε δ κ η γ D : ℝ} {l m n j i k : ℕ}

def weight (l : ℕ) (s : ℝ) : ℂ := ((Real.exp (-s) : ℂ))^l

def transport (U : Terms) (l : ℕ) (p : Plane) : Plane → Wave :=
  (fun y : Plane => weight l y.2) • (U l ∘ flow p)

def coeff (U : Terms) (l : ℕ) (ρ t : ℝ) : Wave :=
  ((t:ℂ)^l)⁻¹ • U l (ρ,t)

lemma weight_smooth (l : ℕ) : ContDiff ℝ ∞ (weight l) := by
  unfold weight
  exact (Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp contDiff_id.neg)).pow _

lemma transport_at (ha : Amp I (U l)) (ho : IsOpen I) (hp : p ∈ Sector I) :
    ContDiffAt ℝ ∞ (fun q : Plane × Hub => observe (transport U l q.1) q.2) (p,0) :=
  scaled (d := fun _ y => weight l y.2) (F := fun p => U l ∘ flow p)
    ((weight_smooth l).comp (contDiff_snd.comp contDiff_snd)).contDiffAt
    (smooth ha ho hp) (rapid ha ho hp)

lemma transport_rapid (ha : Amp I (U l)) (ho : IsOpen I) (hp : p ∈ Sector I) :
    ∀ᶠ y : Hub in 𝓝 0, rapidWave (transport U l p y.1) := by
  filter_upwards [restrict (P := fun p y => rapidWave (U l (flow p y))) (rapid ha ho hp)]
    with y hy
  exact smul_rapid hy _

lemma rescale (U : Terms) (l : ℕ) (ρ t : ℝ) :
    ((t:ℂ)^l)⁻¹ • transport U l (ρ,t) =
    fun y : Plane => coeff U l (ρ*Real.exp y.1) (t*Real.exp y.2) := by
  funext y
  change ((t:ℂ)^l)⁻¹ • (weight l y.2 • U l (flow (ρ,t) y)) = _
  simp only [weight,flow,coeff,Real.exp_neg,
    Complex.ofReal_inv,Complex.ofReal_mul,inv_pow,mul_pow,mul_inv,smul_smul]

lemma coeff_regular (ha : Amp I (U l)) (ho : IsOpen I) (hr : ρ ∈ I) (ht : 0 < t) (z x : ℝ) :
    ContDiffAt ℝ ∞ (fun w : ℝ × ℝ × ℝ × ℝ => coeff U l w.1 w.2.1 w.2.2.1 w.2.2.2)
      (ρ,t,z,x) := by
  have hs := (ha.regular ho (p := (ρ,t)) ⟨hr,trivial⟩ z x).comp
    (f := fun w : ℝ × ℝ × ℝ × ℝ => ((w.1,w.2.1),w.2.2)) (ρ,t,z,x)
    ((contDiffAt_fst.prodMk contDiffAt_snd.fst).prodMk contDiffAt_snd.snd)
  have hc : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ × ℝ × ℝ => (w.2.1:ℂ)^l) (ρ,t,z,x) :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)).contDiffAt.pow _
  exact (hc.inv (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ht.ne'))).smul hs

end Corner.ShapeTransport
