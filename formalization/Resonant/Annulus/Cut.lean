module
public import Resonant.Annulus.Range
@[expose] public noncomputable section
namespace Corner.Annulus
open Set Filter Topology Metric
open scoped ContDiff Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open MeasureTheory Physical Outside Locality
variable {N : ℕ} {d : Data N} {D : Set (E N)} {x y : E N}
  {v : Normal} {p : Pulses N} {U V : Family N} {g f φ ψ : Field N} {χ χ₁ χ₂ : Line}
  {i j n k J : ℕ} {a b c ρ r s t h C L γ ε K P : ℝ} {T : Collar d}
  {H : ℕ → ℝ} {Y : Set (Field N)} {ι : Type}

def coord (T : Collar d) (x : E N) := Zoom.root d (T.π x) * T.ρ x
def coeff (T : Collar d) (x : E N) := d.κ (T.π x) ^ (-2/3 : ℝ)

lemma smooth_fields (hd : Geometry d) (hx : x ∈ RefBuild.region T) :
    ContDiffAt ℝ ∞ (coord T) x ∧ ContDiffAt ℝ ∞ (coeff T) x := by
  obtain ⟨_,hr,hp,hy,_⟩ := T.local_info _ hx
  have hκ := (Zoom.kappa_around hd hy).self_of_nhds
  refine ⟨(hκ.2.comp x hp).mul hr,?_⟩
  have he : coeff T = fun x => ((Zoom.root d (T.π x))^2)⁻¹ := by
    funext z
    have hh : 0 ≤ d.κ (T.π z) := norm_nonneg _
    rw [coeff,Zoom.root,← Real.rpow_mul_natCast hh _ 2,← Real.rpow_neg hh]
    norm_num
  rw [he]
  exact ((hκ.2.comp x hp).pow 2).inv (pow_ne_zero _ (Real.rpow_pos_of_pos hκ.1 _).ne')

lemma cut_smooth (hc : SliceCut d D a b f)
    (hg : Smooth (strip d D b) g) : ContDiff ℝ ∞ (f*g) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ strip d D b
  · exact hc.reg.contDiffAt.mul (hg x hx)
  apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
  filter_upwards [hc.off hx] with y hy
  rw [Pi.mul_apply,hy,Pi.zero_apply,zero_mul]

lemma scaled_cut (hd : Geometry d) (hD : Label d D) (hc : SliceCut d D a b f)
    (T : Collar d) : ContDiff ℝ ∞ (f * coord T) ∧ ContDiff ℝ ∞ (f * coeff T) := by
  have he (x) (hx : x ∈ strip d D b) : x ∈ RefBuild.region T := by
    obtain ⟨y,hy,t,ht,rfl⟩ := hx
    exact RefBuild.atR_mem hd (hD.1 hy) ((abs_le.mpr ht).trans_lt (hc.stop.trans T.radius))
  exact ⟨cut_smooth hc fun x hx => (smooth_fields hd (he x hx)).1,
    cut_smooth hc fun x hx => (smooth_fields hd (he x hx)).2⟩

lemma read_coord (hD : Label d D) (hcut : SliceCut d D a b f)
    (T : Collar d) (hy : y ∈ D) (ht : |t| ≤ a) :
    (f * coord T) (d.atR y t) = d.κ y^(1/3:ℝ) * t ∧
    (f * coeff T) (d.atR y t) = d.κ y^(-2/3:ℝ) := by
  have h₁ := hcut.on (d.atR y t) ⟨y,hy,t,abs_le.mp ht,rfl⟩
  have h₂ := T.inverse _ (hD.1 hy) _ (ht.trans_lt (hcut.lt.trans (hcut.stop.trans T.radius)))
  simp only [Pi.mul_apply,coord,coeff,h₁,one_mul,h₂.1,h₂.2,Zoom.root,and_self]

end Corner.Annulus
