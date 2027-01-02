module
public import Resonant.Reference.PacketJet

@[expose] public noncomputable section
namespace Corner.RefBuild
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open NormalODE
variable {O S K : Set (E N)} {U V Y Z : E N → Line} {m n : ℤ}
    {p q ρ : Field N} {s σ t : ℝ} {v : Normal} {i j k : ℕ}

variable {A B : Line} {a b c : ℝ} {γ δ : Field N} {W : Coeff N} {l : ℕ}

lemma helm_add (hu : Modes A) (hv : Modes B) : helm (A+B) = helm A + helm B := by
  simp only [helm,iteratedDeriv_succ,iteratedDeriv_zero,
    deriv_sum hu.diff hv.diff,deriv_sum hu.der.diff hv.der.diff]
  abel

lemma helm_scale (c : ℝ) (hu : Modes A) : helm (c • A) = c • helm A := by
  simp only [helm,iteratedDeriv_succ,iteratedDeriv_zero,
    deriv_scale c hu.diff,deriv_scale c hu.der.diff,smul_sub]

def liftH (Y : E N → Line) := fun x => helm (Y x)

lemma Packet.inverse (h : Packet K Z) : ∃ Y, Packet K Y ∧ Germ K (liftH Y) Z := by
  induction h with
  | @wave p V hp hv =>
    obtain ⟨A,hA,he⟩ := hv.solve
    refine ⟨_,Packet.wave hp hA,fun x _ => Eventually.of_forall fun y => ?_⟩
    change helm (p y • A) = p y • V
    rw [helm_scale _ hA,he]
  | add _ _ hi hj =>
    obtain ⟨Y,hY,he⟩ := hi
    obtain ⟨Z,hZ,he'⟩ := hj
    refine ⟨_,hY.add hZ,Germ.trans ?_ (he.add he')⟩
    intro x hx
    filter_upwards [hY.modes hx,hZ.modes hx] with y hy hz
    exact helm_add hy hz
  | congr _ he hi =>
    obtain ⟨Y,hY,hh⟩ := hi
    exact ⟨Y,hY,hh.trans he⟩

lemma helm_add_kernel (hv : Modes A) (c : ℝ) :
    helm (A + c • pulse 1 0) = helm A := by
  rw [helm_add hv (Modes.scale c (Modes.wave _ le_rfl 0)),
    helm_scale _ (Modes.wave _ le_rfl 0),helm_kernel,smul_zero,add_zero]

lemma slope_add_kernel (hv : Modes A) (c : ℝ) :
    deriv (A + c • pulse 1 0) 0 = deriv A 0 - c := by
  rw [deriv_sum hv.diff (Modes.scale c (Modes.wave _ le_rfl 0)).diff,
    deriv_scale _ (Modes.wave _ le_rfl 0).diff,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    pulse_one_deriv]
  ring

def principal (γ : Field N) (Y : E N → Line) :=
  coeff (fun x => (γ x)^2) * liftH Y

lemma Packet.solve (h : Packet K Z) (hg : Positive K γ) (hp : Smooth K p) :
    ∃ Y, Packet K Y ∧ Germ K (principal γ Y) Z ∧ ∀ x ∈ K, deriv (Y x) 0 = p x := by
  have ht : Smooth K (fun x => ((γ x)^2)⁻¹) :=
    fun _ hx => ((hg.1 _ hx).pow _).inv (pow_ne_zero _ (hg.2 _ hx).ne')
  obtain ⟨U,hu,he⟩ := ((Packet.fixed ht).mul h).inverse
  let c := fun x => deriv (U x) 0 - p x
  have hc : Smooth K c := fun _ hx => (hu.slope _ hx).sub (hp _ hx)
  refine ⟨_,hu.add (Packet.wave hc (Modes.wave 1 le_rfl 0)),?_,?_⟩
  · intro x hx
    filter_upwards [he x hx,hu.modes hx,(hg.1 x hx).continuousAt.eventually_ne (hg.2 x hx).ne']
      with y he hy hγ
    change helm (U y) = _ at he
    change coeff (fun x => (γ x)^2) y * helm (U y + c y • pulse 1 0) = Z y
    rw [helm_add_kernel hy,he]
    ext
    simp only [coeff,Pi.mul_apply]
    exact mul_inv_cancel_left₀ (pow_ne_zero _ hγ) _
  intro x hx
  change deriv (U x + c x • pulse 1 0) 0 = p x
  rw [slope_add_kernel (hu.modes hx).self_of_nhds]
  exact sub_sub_cancel ..

end Corner.RefBuild
