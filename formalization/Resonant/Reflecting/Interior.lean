module
public import Resonant.Reflecting.Weight

@[expose] public noncomputable section
namespace Corner.Reflecting
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Flatten
variable {N : ℕ} {d e : Data N} {x y z a n : E N} {u w f g p q : Field N}
  {i j k : ℕ} {ρ r s t C K ε : ℝ}

def score (f g p : Field N) (ρ : ℝ) (v : E N × E N) :=
  (f v.1 - arc ρ (dist v.1 v.2)*p v.1) + (g v.2 - arc ρ (dist v.1 v.2)*p v.2)

lemma score_swap (f g p : Field N) (ρ : ℝ) (x y : E N) :
    score f g p ρ (x,y) = score g f p ρ (y,x) := by
  simp only [score,dist_comm x y,add_comm]

lemma branch (ha : ‖a‖ = 1) (hr : 0 ≤ r) (hs : r ≤ ρ) (hρ : ρ ≤ 1) (ht : C*ρ ≤ 1/10)
    (hp : Vertex p x C) (hf : ContDiffAt ℝ 2 f x) (hl : -1 ≤ Lap f x)
    (L : E N ≃ₗᵢ[ℝ] E N) :
    let F := shift x L f - curve ρ r a * shift x L p
    ContDiffAt ℝ 2 F 0 ∧ 3 ≤ Lap F 0 := by
  have hm : ContDiffAt ℝ 2 (curve ρ r a * shift x L p) 0 :=
    (curve_smooth _ _ _).contDiffAt.mul (hp.shifted L).smooth
  refine ⟨(shifted hf L).sub hm,?_⟩
  have he : Lap (shift x L f) 0 = Lap f x := Zoom.lap_affine L hf
  have h₀ : Lap (shift x L f - curve ρ r a * shift x L p) 0 =
      Lap (shift x L f) 0 - Lap (curve ρ r a * shift x L p) 0 :=
    Zoom.lap_sub (shifted hf L) hm
  rw [h₀,he]
  linarith [bend ha hr hs hρ ht (hp.shifted L)]

lemma interior (hne : x ≠ y) (hs : dist x y ≤ ρ) (hρ : ρ ≤ 1) (ht : C*ρ ≤ 1/10)
    (hp : Vertex p x C) (hp' : Vertex p y C)
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g y)
    (hl : -1 ≤ Lap f x) (hl' : -1 ≤ Lap g y) :
    ¬ IsLocalMax (score f g p ρ) (x,y) := by
  intro h
  let r := dist x y
  let a := r⁻¹ • (x-y)
  have hr : 0 < r := dist_pos.mpr hne
  have ha : ‖a‖ = 1 := by
    rw [show a = _ • _ from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),
      ← dist_eq_norm]
    exact inv_mul_cancel₀ hr.ne'
  have hxy : x-y = r • a := (smul_inv_smul₀ hr.ne' _).symm
  let L := LinearIsometryEquiv.refl ℝ (E N)
  let F := shift x L f - curve ρ r a * shift x L p
  let G := shift y (R a) g - curve ρ r a * shift y (R a) p
  obtain ⟨hF,h₁⟩ := branch ha hr.le hs hρ ht hp hf hl L
  obtain ⟨hG,h₂⟩ := branch ha hr.le hs hρ ht hp' hg hl' (R a)
  have hm : IsLocalMax (F + G) 0 := by
    have hh : Tendsto (fun z => (x+z,y+R a z)) (𝓝 0) (𝓝 (x,y)) := by
      simpa using (show Continuous (fun z => (x+z,y+R a z)) by fun_prop).tendsto 0
    filter_upwards [hh.eventually h,Zoom.mirror_dist ha hr hxy] with z hz hd
    simpa [score,F,G,L,shift,curve,hd,r] using hz
  have he : Lap (F+G) 0 = Lap F 0 + Lap G 0 := hF.laplacian_add hG
  have hh := lap_nonpos (hF.add hG) hm
  change Lap (F+G) 0 ≤ 0 at hh
  rw [he] at hh
  exact (by linarith : ¬ (Lap F 0 + Lap G 0 ≤ 0)) hh

end Corner.Reflecting
