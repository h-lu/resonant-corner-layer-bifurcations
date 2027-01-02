module
public import Resonant.FibreJet.Metric

@[expose] public noncomputable section
namespace Corner.FibreJet
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {v : Normal} {M : Cylinder} {P : Revolution} {Y : ℝ → Cylinder}
  {F G U : (ℝ × ℝ) → Line} {f g : Line} {a b x h c r s u t C B ε δ ρ η : ℝ}
  {n m j i : ℕ} {K : Set ℝ} {W : ShapeJets} {p : ℝ × ℝ}
  {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
open NormalODE ShapeAngle
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {O : Set X} {H J : X → Line} {b₀ b₁ : X → ℝ} {m₀ m₁ : ℤ}
  {V : Line}
open ShapeODE
variable {E₀ E₁ E₂ : Plane → ℝ → Line} {A : ℝ → Line} {I : Set ℝ} {S : ℕ → Profile}
open ShapeTaylor
open ShapeMetric (second radial_second)
open ShapeDefect (trunc_congr base_eq drs dxs Prefix qterm pterm q_order p_order)
open FibreShape (height Positive radial_height)
variable {l : ℕ}
variable {L : Drift P}

def parallel (L : Drift P) (S : ℕ → Profile) (j : ℕ) : ShapeTaylor.Path :=
  radialPath (L.X) * trunc j (dxs S) + radialPath (second P) * trunc j (dxs (dxs S))

def error (L : Drift P) (S : ℕ → Profile) (j k : ℕ) : ShapeTaylor.Path :=
  trunc j S * trunc j S - trunc j (drs S 2) - trunc k (qterm P) * trunc k (qterm P) -
    (fun _ _ h => h) * trunc k (pterm P) -
    (fun _ _ h => h) * radialPath (L.H) * trunc j (drs S 1) -
    (fun _ _ h => h^2) * parallel L S j

lemma parallel_order (hf : TorusFamily P) (hs : Prefix P.I j S) :
    Orderly P.I 1 (parallel L S j) := by
  have h₁ := ((L.regX).path hf.1).mul ((hs.dx hf.1).order hf.1) hf.1
  have h₂ := ((radial_second hf).path hf.1).mul (((hs.dx hf.1).dx hf.1).order hf.1) hf.1
  exact h₁.add h₂ hf.1

lemma error_order (hf : TorusFamily P) (hs : Prefix P.I j S) (k : ℕ) :
    Orderly P.I 2 (error L S j k) := by
  have ho := hf.1
  have hw := hs.order ho
  have hq := q_order hf k
  have hp := ((first_order ho).mul (p_order hf k) ho).mono (by decide : (-1:ℤ)+0 ≤ 2)
  have hc := ((first_order ho).mul ((L.regH).path ho) ho).mul
    ((hs.dr 1).order ho) ho
  have ht := (factor_order ho 2).mul (parallel_order (L := L) hf hs) ho
  have hx : Orderly P.I 2 (trunc j S * trunc j S - trunc j (drs S 2)) :=
    (hw.mul hw ho).sub (((hs.dr 2).order ho).mono (by decide)) ho
  exact (((hx.sub (hq.mul hq ho) ho).sub hp ho).sub (hc.mono (by decide)) ho).sub
    (ht.mono (by decide)) ho


def increment (L : Drift P) (S : ℕ → Profile) (j : ℕ) (p : Plane) (s h : ℝ) :=
  2 * trunc j S p s h * S j p s + h^j*(S j p s)^2 - drs S 2 j p s -
  h * L.H p (h*s) * drs S 1 j p s -
  h^2 * (L.X p (h*s) * dxs S j p s + second P p (h*s) * dxs (dxs S) j p s)

lemma increment_eq (L : Drift P) (S : ℕ → Profile) (j k : ℕ) (p : Plane) (s h : ℝ) :
    error L S (j+1) k p s h = error L S j k p s h + h^j*increment L S j p s h := by
  simp only [error,parallel,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,radialPath,increment,
    trunc_next]
  ring

lemma increment_reg (hf : TorusFamily P) (hs : Prefix P.I j S) (hp : p ∈ Sector P.I) (s : ℝ) :
    ContDiffAt ℝ ∞ (increment L S j p s) 0 := by
  have hw := (hs.order hf.1).reg p hp s
  have hc : ContDiffAt ℝ ∞ (fun h => L.H p (h*s)) 0 :=
    ((L.regH).path hf.1).reg p hp s
  have hl : ContDiffAt ℝ ∞ (fun h => L.X p (h*s)) 0 :=
    ((L.regX).path hf.1).reg p hp s
  have hm : ContDiffAt ℝ ∞ (fun h => second P p (h*s)) 0 :=
    ((radial_second hf).path hf.1).reg p hp s
  unfold increment
  exact (((((contDiffAt_const.mul hw).mul contDiffAt_const).add
    ((contDiffAt_id.pow _).mul contDiffAt_const)).sub contDiffAt_const).sub
    ((contDiffAt_id.mul hc).mul contDiffAt_const)).sub
    ((contDiffAt_id.pow _).mul ((hl.mul contDiffAt_const).add (hm.mul contDiffAt_const)))

lemma increment_zero (h₀ : S 0 = lead v P) (j : ℕ) (p : Plane) (s : ℝ) :
    increment L S (j+1) p s 0 = act (lead v P) (S (j+1)) p s := by
  simp only [increment,trunc_zero,h₀,zero_pow (Nat.succ_ne_zero j),zero_mul,zero_pow
    (by decide : 2 ≠ 0),sub_zero,add_zero,drs,rd,act,A]
  ring

def rhs (L : Drift P) (S : ℕ → Profile) (j : ℕ) : Profile :=
  fun p s => -(j.factorial:ℝ)⁻¹ * jet (error L S j (j+1)) j p s

lemma rhs_order (hf : TorusFamily P) (hs : Prefix P.I j S) :
    Growing P.I ((j+2:ℕ):ℤ) (rhs L S j) := by
  rw [Nat.cast_add,Nat.cast_ofNat,add_comm]
  exact ((error_order (L := L) hf hs (j+1)).bound j).scale_by hf.1 _

lemma successor (hf : TorusFamily P) (hs : Prefix P.I (j+1) S) (h₀ : S 0 = lead v P)
    (he : ∀ p ∈ Sector P.I, act (lead v P) (S (j+1)) p = rhs L S (j+1) p)
    (hp : p ∈ Sector P.I) (s : ℝ) :
    jet (error L S (j+2) (j+2)) (j+1) p s = 0 := by
  apply exactly (j+1) ((error_order (L := L) hf hs (j+2)).reg p hp s) (increment_reg (L := L) hf hs hp s)
    (increment_eq L S (j+1) (j+2) p s)
  rw [increment_zero h₀,he p hp]
  rfl

end Corner.FibreJet
