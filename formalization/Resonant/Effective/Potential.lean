module
public import Resonant.Effective.First

@[expose] public noncomputable section
namespace Corner.Effective
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
open Physical Outside
open SliceForm (tang tang_inner symmetry perp)
open Virial (divergence)
open Compression (window short)
variable {N n : ℕ} {d : Data N} {x y z e w : E N} {D : Set (E N)} {T : Collar d}
  {f g u p q V : Field N} {X Y : E N → E N} {χ η : Line} {v : Normal} {W : Coeff N}
  {r t a b c h C ε δ : ℝ} {i j m : ℕ}
open Surface (C2 Sheet grad energy form op)
variable {B : Sheet N} {ρ : Field N} {ξ ζ : B.space} {l ℓ : ℝ}
open NormalODE (Both Positive load)
variable {U : Family N} {O : Set (E N)} {F : E N → Line} {m₀ : ℤ}

def moment (v : Normal) (d : Data N) (F : E N → Line) (y : E N) :=
  2 * ⟪load (F * fiber v d) y,load (fiber v d) y⟫

lemma moment_reg (hv : Calibrated v) (hd : Geometry d) (hF : Both (RefBuild.region T) 2 F)
    (hy : y ∈ d.surface) :
    ContDiffAt ℝ ∞ (moment v d F) y ∧
    moment v d F y = 2 * ∫ t, F y t * fiber v d y t ^ 2 := by
  obtain ⟨O,hs,ho,hy'⟩ := _root_.mem_nhds_iff.mp
    ((T.near hd hy).and (Zoom.kappa_around hd hy))
  have hp := fibre hv hd ho
    (fun _ hx => (T.local_info _ (hs hx).1).1) (fun _ hx => (hs hx).2.1)
  have hf := (hp (-1)).bound
  have ht := ((hF.restrict (fun _ hx => (hs hx).1)).mul (hp (-3)) ho).bound
  have hu : NormalODE.Bound O (-1) (F * fiber v d) := ht
  constructor
  · exact contDiffAt_const.mul
      (((hu.load_smooth ho).contDiffAt (ho.mem_nhds hy')).inner ℝ
        ((hf.load_smooth ho).contDiffAt (ho.mem_nhds hy')))
  rw [moment,Tangential.LineForm.inner_ae (hu.ae hy') (hf.ae hy')]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  simp only [Pi.mul_apply,sq,mul_assoc]

lemma coefficient (hv : Calibrated v) (hd : Geometry d) (hD : Label d D)
    (hu : Reference v d D U) (hW : Expansion v d D U W) :
    ∃ b : Field N, Smooth d.surface b ∧ EqOn b (beta v d W) D := by
  obtain ⟨T,F,hF,h⟩ := canonical hv hd hD hu hW
  refine ⟨moment v d F,fun _ hy => (moment_reg hv hd hF hy).1,?_⟩
  intro y hy
  rw [(moment_reg hv hd hF (hD.1 hy)).2,beta,h hy]

lemma dataset (hv : Calibrated v) (B : Sheet N) (hne : B.D.Nonempty)
    (hu : Reference v B.d B.D U) (hW : Expansion v B.d B.D U W) (hh : 0 < h) :
    ∃ V : Field N, ∃ s : SurfaceSpec.DataSet B (h^2) V 1,
      SurfaceSpec.Matches s v W h := by
  obtain ⟨b,hb,he⟩ := coefficient hv B.hd B.label hu hW
  refine ⟨fun y => h * b y - alpha v B.d y,
    ⟨hne,sq_pos_of_pos hh,?_,fun _ _ => contDiffAt_const,fun _ _ => one_pos⟩,
    rfl,fun y hy => by rw [he hy]⟩
  intro y hy
  exact (contDiffAt_const.mul (hb y (B.label.1 hy))).sub (alpha_reg B.hd v y (B.label.1 hy))

theorem ordered (hv : Calibrated v) (hd : Geometry d) (hD : Label d D) (hne : D.Nonempty)
    (hu : Reference v d D U) (hW : Expansion v d D U W) (hh : 0 < h) :
    ∃ levels : ℕ → ℝ, Monotone levels ∧ Tendsto levels atTop atTop ∧
      (∀ i, SurfaceOrdered v d D W h (i+1) (levels i)) ∧
      ∀ S : Set ℝ, BddAbove S → SurfaceCount v d D W h S (levels ⁻¹' S).ncard := by
  obtain ⟨V,s,hm⟩ := dataset hv ⟨d,D,hd,hD⟩ hne hu hW hh
  obtain ⟨A⟩ := SurfaceSpec.expansion s
  exact ⟨A.val,A.mono,A.limit,A.ordered hm,fun _ hS => A.count hm hS⟩

end Corner.Effective
