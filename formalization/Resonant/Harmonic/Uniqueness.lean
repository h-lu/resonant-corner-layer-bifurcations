module
public import Resonant.Harmonic.Kernel

@[expose] public noncomputable section
namespace Corner.Harmonic
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Shell
variable {g : E N ≃ₗᵢ[ℝ] E N} {u f : Field N} {B θ : ℝ} {M : ℕ}
open Physical Outside
variable {i j : Fin N} {F : E N →ₗ[ℝ] E N}
open Flatten
variable {m j₀ : ℕ} {w v₀ e₀ : E N} {F₀ G₀ : Field N}

lemma Fixed.smul (hf : Fixed w p) (b : ℝ) : Fixed w (b • p) :=
  fun g hg x => by rw [Pi.smul_apply,Pi.smul_apply,hf g hg]
lemma Fixed.sub (hf : Fixed w p) (hg : Fixed w q) : Fixed w (p-q) :=
  fun g ht x => by rw [Pi.sub_apply,Pi.sub_apply,hf g ht,hg g ht]

lemma Fixed.vanish (hf : Fixed w p) (hp : Solid l p) (hN : 2 ≤ N)
    (hw : w ∈ sphere N) (hz : p w = 0) : p = 0 := by
  induction l generalizing p with
  | zero => exact funext fun x => (hp.constant (x := x) (y := w)).trans hz
  | succ l ih =>
    apply hf.kernel hN hp hw
    apply ih (hf.lower hp.reg) (hp.lower w)
    rw [D,hp.euler,hz,mul_zero]

lemma Fixed.unique (hf : Fixed w p) (hg : Fixed w q) (hp : Solid l p) (hq : Solid l q)
    (hN : 2 ≤ N) (hw : w ∈ sphere N) (he : p w = q w) : p = q := by
  apply sub_eq_zero.mp
  apply (hf.sub hg).vanish (hp.sub hq) hN hw
  exact sub_eq_zero.mpr he

open ShellPolar

def size (w : E N) (l : ℕ) := Real.sqrt (avg (gegen w l * gegen w l))
def normalized (w : E N) (l : ℕ) := (size w l)⁻¹ • gegen w l

lemma size_pos (hN : 3 ≤ N) (hw : w ∈ sphere N) (l : ℕ) : 0 < size w l :=
  Real.sqrt_pos.mpr ((solid w l).square_pos (by omega) hw (north_pos hN hw l).ne')

lemma size_sq (hN : 3 ≤ N) (hw : w ∈ sphere N) (l : ℕ) :
    size w l ^ 2 = avg (gegen w l * gegen w l) :=
  Real.sq_sqrt ((solid w l).square_pos (by omega) hw (north_pos hN hw l).ne').le

lemma avg_scale (p : Field N) (a : ℝ) (k : ℕ) :
    avg (fun x => ((a • p) x)^k) = a^k * avg (fun x => (p x)^k) := by
  simp only [avg,Pi.smul_apply,smul_eq_mul,mul_pow,integral_const_mul]

lemma zonal (hN : 3 ≤ N) (l : ℕ) : Zonal N l (normalized (pole N) l) := by
  have hw := pole_mem (N := N) (by omega)
  have hh := (solid (pole N) l).smul (size (pole N) l)⁻¹
  have hi := size_pos hN hw l
  refine ⟨hh.reg,hh.lap,hh.scale,mul_pos (inv_pos.mpr hi) (north_pos hN hw l),?_,
    (fixed _ _).smul _⟩
  change avg (fun x => (normalized (pole N) l x)^2) = 1
  rw [normalized,avg_scale,inv_pow]
  have he : avg (fun x => (gegen (pole N) l x)^2) = size (pole N) l ^ 2 := by
    rw [size_sq hN hw]
    simp only [sq,Pi.mul_def]
  rw [he,inv_mul_cancel₀ (by positivity)]

theorem zonal_unique (hN : 3 ≤ N) (hp : Zonal N l p) (hq : Zonal N l q) : p = q := by
  obtain ⟨hp,hp',hp'',h₁,h₂,h₃⟩ := hp
  obtain ⟨hq,hq',hq'',h₄,h₅,h₆⟩ := hq
  have hv : Fixed (pole N) q := h₆
  have hw : Fixed (pole N) p := h₃
  have hu : Solid l q := ⟨hq,hq',hq''⟩
  let c := p (pole N) / q (pole N)
  have hc : 0 < c := div_pos h₁ h₄
  have he : p = c • q := hw.unique (hv.smul c) ⟨hp,hp',hp''⟩ (hu.smul c)
    (by omega) (pole_mem (by omega)) (div_mul_cancel₀ _ h₄.ne').symm
  change avg (fun x => (p x)^2) = 1 at h₂
  change avg (fun x => (q x)^2) = 1 at h₅
  rw [he,avg_scale,h₅,mul_one] at h₂
  have h : c = 1 := by nlinarith
  rw [h,one_smul] at he
  exact he

end Corner.Harmonic
