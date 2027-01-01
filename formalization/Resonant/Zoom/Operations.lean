module
public import Resonant.Zoom.Germ

@[expose] public noncomputable section
namespace Corner.Zoom
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical Up
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e v a : E N} {r s : ℝ} {f g u V : Field N} {F Φ : E N → E N}
variable {ι : Type} {l : Filter ι} {A B P Q : ι → Field N}

variable {U : Ultrafilter ι}
variable {X Y Z T : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup T] [NormedSpace ℝ T]
variable {a : ι → X} {b : X} {m : ι → X → Y} {m₀ : X → Y}
    {k : ι → X → Z} {k₀ : X → Z}



lemma differentiates (hf : ContDiffAt ℝ ∞ m₀ b) : ∀ᶠ y in 𝓝 b, DifferentiableAt ℝ m₀ y :=
  ((hf.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by decide)).mono fun _ t =>
    t.differentiableAt (by decide)

namespace Germ
lemma add {q : ι → X → Y} {q₀ : X → Y} (h : Germ l a b n m m₀) (k : Germ l a b n q q₀) :
    Germ l a b n (fun i x => m i x + q i x) (fun x => m₀ x + q₀ x) := by
  induction n generalizing Y with
  | zero =>
    exact ⟨(h.reg.and k.reg).mono fun _ t => t.1.add t.2,h.smooth.add k.smooth,h.val.add k.val⟩
  | succ n ih =>
    refine ⟨(h.reg.and k.reg).mono fun _ t => t.1.add t.2,h.smooth.add k.smooth,h.val.add k.val,
      ((ih h.der k.der).congr ?_ ?_).jets⟩
    · filter_upwards [h.reg,k.reg] with i hi hk
      filter_upwards [differentiates hi,
        differentiates hk] with x hx hx'
      exact (fderiv_fun_add hx hx').symm
    · filter_upwards [differentiates h.smooth,
        differentiates k.smooth] with x hx hx'
      exact (fderiv_fun_add hx hx').symm

lemma linear (h : Germ l a b n m m₀) (L : Y →L[ℝ] Z) :
    Germ l a b n (fun i x => L (m i x)) (fun x => L (m₀ x)) := by
  induction n generalizing Y Z with
  | zero => exact ⟨h.reg.mono fun _ t => L.contDiff.contDiffAt.comp _ t,
      L.contDiff.contDiffAt.comp _ h.smooth,(L.continuous.tendsto _).comp h.val⟩
  | succ n ih =>
    refine ⟨h.reg.mono fun _ t => L.contDiff.contDiffAt.comp _ t,
      L.contDiff.contDiffAt.comp _ h.smooth,(L.continuous.tendsto _).comp h.val,
      ((ih h.der (L.postcomp X)).congr ?_ ?_).jets⟩
    · filter_upwards [h.reg] with i hi
      filter_upwards [differentiates hi] with x hx
      exact (L.hasFDerivAt.comp x hx.hasFDerivAt).fderiv.symm
    · filter_upwards [differentiates h.smooth] with x hx
      exact (L.hasFDerivAt.comp x hx.hasFDerivAt).fderiv.symm

lemma bilinear (h : Germ l a b n m m₀) (g : Germ l a b n k k₀) (L : Y →L[ℝ] Z →L[ℝ] T) :
    Germ l a b n (fun i x => L (m i x) (k i x)) (fun x => L (m₀ x) (k₀ x)) := by
  induction n generalizing Y Z T with
  | zero =>
    have hp : Continuous (fun z : Y × Z => L z.1 z.2) := by fun_prop
    exact ⟨((h.linear L).reg.and g.reg).mono fun _ t => t.1.clm_apply t.2,
      (h.linear L).smooth.clm_apply g.smooth,(hp.tendsto _).comp (h.val.prodMk_nhds g.val)⟩
  | succ n ih =>
    have hp : Continuous (fun z : Y × Z => L z.1 z.2) := by fun_prop
    refine ⟨((h.linear L).reg.and g.reg).mono fun _ t => t.1.clm_apply t.2,
      (h.linear L).smooth.clm_apply g.smooth,(hp.tendsto _).comp (h.val.prodMk_nhds g.val),
      (((ih h.down g.der (L.precompR X)).add (ih h.der g.down (L.precompL X))).congr ?_ ?_).jets⟩
    · filter_upwards [h.reg,g.reg] with i hi hk
      filter_upwards [differentiates hi,
        differentiates hk] with x hx hx'
      exact (L.hasFDerivAt_of_bilinear hx.hasFDerivAt hx'.hasFDerivAt).fderiv.symm
    · filter_upwards [differentiates h.smooth,
        differentiates g.smooth] with x hx hx'
      exact (L.hasFDerivAt_of_bilinear hx.hasFDerivAt hx'.hasFDerivAt).fderiv.symm

lemma comp {w : ι → Y → Z} {w₀ : Y → Z}
    (g : Germ l (fun i => m i (a i)) (m₀ b) n w w₀) (h : Germ l a b n m m₀) :
    Germ l a b n (fun i x => w i (m i x)) (fun x => w₀ (m₀ x)) := by
  induction n generalizing Z with
  | zero => exact ⟨(g.reg.and h.reg).mono fun _ t => t.1.comp _ t.2,
      g.smooth.comp _ h.smooth,g.val⟩
  | succ n ih =>
    refine ⟨(g.reg.and h.reg).mono fun _ t => t.1.comp _ t.2,g.smooth.comp _ h.smooth,g.val,
      (((ih g.der h.down).bilinear h.der (ContinuousLinearMap.compL ℝ X Y Z)).congr ?_ ?_).jets⟩
    · filter_upwards [h.reg,g.reg] with i hi hk
      filter_upwards [differentiates hi,
        hi.continuousAt.eventually (differentiates hk)] with x hx hx'
      exact (fderiv_comp x hx' hx).symm
    · filter_upwards [differentiates h.smooth,
        h.smooth.continuousAt.eventually (differentiates g.smooth)] with x hx hx'
      exact (fderiv_comp x hx' hx).symm

end Germ

end Corner.Zoom

