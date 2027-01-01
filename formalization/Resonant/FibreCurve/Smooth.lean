module
public import Resonant.FibreCurve.Build

@[expose] public noncomputable section
namespace Corner.FibreCurve
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Curve (Circuit scale gate gate_spec)
open Rotation (ray pole_norm section_eq)
variable {v : Normal} {d : Data 2} {D A : Set (E 2)} {r ρ h z x : ℝ}
  {j : ℕ} {g : ℝ → E 2} {U : Family (2+j)} {Y : Coeff (2+j)}
  {f : E 2 → ℝ} {a : E 2} {M : Cylinder}

lemma foot_smooth (H : Circuit d D g ρ) (j : ℕ) : ContDiff ℝ ∞ (foot j g) :=
  (ray (Rotation.pole j)).contDiff.comp H.smooth

lemma surface (hp : HalfSpace d) (hD : Label d D) (H : Circuit d D g ρ) (r x : ℝ) :
    foot j g x ∈ (rotated d j r).surface := by
  rw [Rotation.surface hp,mem_preimage,foot_mem hp (H.on hD x).1]
  exact H.on hD x

lemma first (hd : Geometry d) (hp : HalfSpace d) (hD : Label d D) (H : Circuit d D g ρ)
    (hW : Expansion v (rotated d j r) (quotient 2 j ⁻¹' A) U Y) (f : Field 2) :
    ContDiff ℝ ∞ (Function.uncurry (build d g ρ j r U Y f).first) ∧
    (∀ z, Function.Periodic ((build d g ρ j r U Y f).first z) period) ∧
    ∃ C > 0, ∀ z x, |(build d g ρ j r U Y f).first z x| ≤ C*(1+z^2) := by
  obtain ⟨hs,hper⟩ := H.amplitude hd hD
  refine ⟨contDiff_iff_contDiffAt.mpr fun p => ?_,fun z x => ?_,?_⟩
  · let F : ℝ × ℝ → E (2+j) × ℝ := fun q => (foot j g q.2,scale d g q.2 * q.1)
    have hf : ContDiff ℝ ∞ F := ((foot_smooth H j).comp contDiff_snd).prodMk
      ((hs.comp contDiff_snd).mul contDiff_fst)
    exact (hW.2.1 1 (foot j g p.2) (surface hp hD H r _) _).comp (f := F) p hf.contDiffAt
  · simp only [build,hper x,foot,Function.comp_apply,H.periodic x]
  obtain ⟨C,hC,hb⟩ := hW.2.2.1 1
  obtain ⟨B,hB,ha⟩ := JetPull.amplitude hs hper
  refine ⟨C*(1+B^2),by positivity,fun z x => ?_⟩
  refine (hb _ (surface hp hD H r x) (scale d g x * z)).trans ?_
  rw [Real.sq_sqrt (by positivity),mul_pow,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  have hi := pow_le_pow_left₀ (abs_nonneg _) (ha x) 2
  rw [sq_abs] at hi
  nlinarith [sq_nonneg z,sq_nonneg B,mul_le_mul_of_nonneg_right hi (sq_nonneg z)]

lemma potential (hd : Geometry d) (hp : HalfSpace d) (hD : Label d D) (H : Circuit d D g ρ)
    (ha : Geometry (rotated d j r)) (hu : SmoothN (rotated d j r) U) (hf : ContDiff ℝ ∞ f)
    (Y : Coeff (2+j)) : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z : ℝ, |z| ≤ 2*Rlog h →
      Function.Periodic ((build d g ρ j r U Y f).potential h z) period ∧
      ∀ x, ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ =>
        (build d g ρ j r U Y f).potential p.1 p.2.1 p.2.2) (h,z,x) := by
  obtain ⟨hs,hper⟩ := H.amplitude hd hD
  filter_upwards [hu,H.inside hd hD,self_mem_nhdsWithin] with h hh hi hpos z hz
  refine ⟨fun x => ?_,fun x => ?_⟩
  · simp only [build,hper x,foot,Function.comp_apply,H.periodic x,(correction_band hd hD H hf).per _ x]
  let F : ℝ × ℝ × ℝ → ℝ × E (2+j) := fun p =>
    (p.1,(rotated d j r).atR (foot j g p.2.2) (p.1 * scale d g p.2.2 * p.2.1))
  have hn : ContDiff ℝ ∞ ((rotated d j r).normal ∘ foot j g) :=
    contDiff_iff_contDiffAt.mpr fun s =>
      (Zoom.normal_inf ha (surface hp hD H _ _)).comp s (foot_smooth H j).contDiffAt
  have hF : ContDiff ℝ ∞ F :=
    contDiff_fst.prodMk (((foot_smooth H j).comp contDiff_snd.snd).add
      (((contDiff_fst.mul (hs.comp contDiff_snd.snd)).mul contDiff_snd.fst).smul
        (hn.comp contDiff_snd.snd)))
  have hx : (F (h,z,x)).2 ∈ (rotated d j r).closed := by
    change (rotated d j r).atR (ray (Rotation.pole j) (g x)) _ ∈ _
    rw [Rotation.atR hd hp (pole_norm j) (H.on hD x).1,Rotation.closed hp,mem_preimage,
      section_eq (pole_norm j) (hp _ (hi z hz x)).le]
    exact hi z hz x
  have he := (JetPull.Z_regular ha hpos hx (hh.2 _ hx)).comp (f := F) (h,z,x) hF.contDiffAt
  exact he.add ((contDiffAt_fst.pow 2).mul
    ((correction_smooth hd hD H hf).comp
      ((contDiff_fst.mul contDiff_snd.fst).prodMk contDiff_snd.snd)).contDiffAt)

end Corner.FibreCurve
